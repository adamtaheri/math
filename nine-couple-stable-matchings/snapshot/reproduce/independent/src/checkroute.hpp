#pragma once
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <vector>
#include <bit>

// Independent normalized routing test, n=9. The parent is responsible for
// choosing the fixed port wiring. Gates are in chronological order.
namespace routing {
using B = __uint128_t;
constexpr B cell(unsigned i,unsigned j){return B(1) << (9*i+j);}
constexpr B row(unsigned i){return B(511) << (9*i);}
constexpr B col(unsigned i){return (((B(1)<<81)-1)/511)<<i;}
struct State {
    B b,t;
};
struct Op {
    B r,c,e;
    int dr,dc;
};
constexpr auto moves=[]{
    std::array<Op,512> tab{};
    for(int j=1;j<9;++j)for(int i=0;i<j;++i)
        tab[(1<<i)|(1<<j)]={row(i),col(i),cell(i,j)|cell(j,i),9*(j-i),j-i};
    return tab;
}();
inline B flip(B b,B m,int d){
    B z=((b>>d)^b)&m;
    return (z<<d)^(z^b);
}
inline State flipRows(State v,const Op& o){
    return {flip(v.b,o.r,o.dr),flip(v.t,o.c,o.dc)};
}
inline State flipCols(State v,const Op& o){
    return {flip(v.b,o.c,o.dc),flip(v.t,o.r,o.dr)};
}
using Set=std::vector<State>;
struct Scratch {
    // Any valid history has at most 36 gates (72 unused off-diagonal
    // cells, at least two consumed per gate). No limit on counts per depth.
    Set level[37];
    struct Entry {unsigned epoch; unsigned index;};
    Entry slots[1u<<15]{};
    unsigned epoch=0;
    inline void start(Set &s) {
        s.clear();
        if(++epoch==0){
            std::fill_n(slots,1u<<15,Entry{});
            ++epoch;
        }
    }
    inline void put(Set &s,B b,B t) {
        if(t<b)std::swap(b,t);
        uint64_t h=uint64_t(b)^uint64_t(b>>64)*0x94d049bb133111ebULL;
        Entry &r=slots[(h*0x9e3779b97f4a7c15ULL)>>(64-15)];
        // Index truncation, if ever reached, can only reduce cache hits.
        // A hit always needs equality of all 81 bits, in this same output.
        if(r.epoch==epoch && s[r.index].b==b)return;
        r={epoch,static_cast<unsigned>(s.size())};
        s.push_back({b,t});
    }
    // Branch through a batch of disjoint swaps. For a valid input, all
    // old couples move off the diagonal, to the cells in 'add'. These
    // cells are untouched by the other swaps of the batch.
    template<int N>
    inline void branch(Set &out, State x, const Op* const* p, B add) {
        if constexpr(N==0) {
            put(out,x.b|add,x.t|add);
        } else {
            const Op &m=**p;
            branch<N-1>(out,flipRows(x,m),p+1,add);
            if(x.b!=x.t)branch<N-1>(out,flipCols(x,m),p+1,add);
        }
    }
    template<int N>
    void batch(const Set &in, Set &out, const Op* const* p, B add) {
        for(auto x:in)if(!(x.b&add))branch<N>(out,x,p,add);
    }
    // Shuffle the newly formed couples simultaneously on both axes.
    // 'order' contains single-bit labels of input men now in each slot.
    // Only the least remaining fresh man represents fresh choices at
    // this output. Conjugate the cycle to realize every excluded order.
    void shuffle(Set &out, State x, int k,const int* ports,int* order,int fresh){
        if(k==1){ put(out,x.b,x.t); return; }
        int blocked=fresh&(fresh-1);
        for(int i=0;i<k;++i){
            if(order[i]&blocked)continue;
            State y=x;
            if(i){
                const Op &o=moves[ports[0]|ports[i]];
                y=flipRows(flipCols(x,o),o);
                std::swap(order[0],order[i]);
            }
            shuffle(out,y,k-1,ports+1,order+1,fresh&~order[0]);
            if(i)std::swap(order[0],order[i]);
        }
    }
    void large(const Set &in, Set &out,int mask){
        int ports[9],cycle[9],order[9],k=0;
        B diag=0;
        while(mask){
            int i=std::countr_zero(unsigned(mask));
            diag|=cell(i,i);
            order[k]=ports[k]=cycle[k]=1<<i;
            ++k;
            mask&=mask-1;
        }
        for(auto x:in){
            int fresh=0;
            for(int j=0;j<k;++j){
                int i=std::countr_zero(unsigned(ports[j]));
                if(!((x.b|x.t)&row(i)))fresh|=ports[j];
            }
            // Fix the first vertex only. Include both cycle orientations.
            // Swapping neighboring columns in cycle order maps column
            // cycle[j] to the old column cycle[j+1], wrapping at the end.
            do{
                State y={x.b|diag,x.t|diag};
                bool ok=true;
                for(int j=1;j<k;++j){
                    int a=std::countr_zero(unsigned(cycle[j-1]));
                    int b=std::countr_zero(unsigned(cycle[j]));
                    if(x.b&cell(a,b)){ok=false;break;}
                    y=flipCols(y,moves[cycle[j-1]|cycle[j]]);
                }
                if(ok && !(y.b&diag))shuffle(out,y,k,ports,order,fresh);
            }while(std::next_permutation(cycle+1,cycle+k));
        }
    }
    bool append(int d,int end,const int *a) {
        if(end>36)return false;
        while(d<end){
            const Set &in=level[d];
            const Op* p[4]; int k=0,used=0;
            B add=0;
            while(d<end && !(used&a[d]) && std::popcount(unsigned(a[d]))==2){
                const Op &o=moves[a[d]];
                p[k++]=&o; used|=a[d++]; add|=o.e;
            }
            if(!k){
                assert(a[d]<512 && std::popcount(unsigned(a[d]))>=3);
                ++d;
            }
            Set &out=level[d];
            start(out);
            switch(k){
                case 0: large(in,out,a[d-1]);break;
                case 1: batch<1>(in,out,p,add);break;
                case 2: batch<2>(in,out,p,add);break;
                case 3: batch<3>(in,out,p,add);break;
                case 4: batch<4>(in,out,p,add);break;
            }
            if(out.empty())return false;
        }
        return !level[end].empty();
    }
};
inline thread_local Scratch stack;
inline void seed() {
    stack.level[0].assign(1,State{0,0});
}
inline bool extend(int olddepth,int depth,const int* masks) {
    return stack.append(olddepth,depth,masks);
}
}
