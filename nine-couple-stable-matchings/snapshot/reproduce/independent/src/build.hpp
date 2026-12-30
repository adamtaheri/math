#pragma once
#include "front.hpp"

// Fresh forward reconstruction. All old numerical rows are one-based.
// The full coordinate is implicit, never a key in the dictionary.
struct Link { int to, op, inc; };
struct State { int addr, high, gain; vector<Link> children; };
inline vector<State> vert;
namespace coorcheck {
constexpr int dead = -10000;
struct Box {
    bitset<256> used;
    vector<B> cap;
    map<string,int> index;
};
inline void build(int threshold,int target) {
    exactcut(threshold,target);
    assert(cell[0].live);
    vector<G>().swap(gain);

    // Locate row starts once; terms are read with multiplicity.
    vector<vector<uint16_t>> rows(ops.size());
    for(size_t q=0;q<ops.size();q++){
        auto &in=ops[q].input;
        auto &s=rows[q];
        s.push_back(0);
        for(size_t j=0;j<in.size();){
            assert(j+in[j]<in.size() && j<65536);
            s.push_back(j);
            j+=1+in[j];
        }
        assert(s.back()==ops[q].last);
    }

    vector<Box> box(cell.size());
    for(int i=int(cell.size())-1;i>=0;i--){
        Cell &a=cell[i];
        if(!a.live){vector<Branch>().swap(a.out);continue;}
        int n=nodes[a.id].z();
        assert(n>0 && n<256);
        Box &b=box[i];
        for(int r=1;r<n;r++)if(b.used[r]){
            int h=nodes[a.id].data[STRIDE*r+a.t];
            assert(h<=255);
            b.cap.push_back(h);
        }
        assert(b.cap.size()==b.used.count());
        // Pull back proper rows plus the full row to all predecessors.
        for(auto [from,q]:F[i].prev){
            assert(from<i && cell[from].live);
            auto &s=rows[q];
            auto &in=ops[q].input;
            int m=nodes[cell[from].id].z();
            assert(int(s.size())==n+1);
            auto pull=[&](int r,int skip){
                auto p=in.data()+s[r];
                for(int j=1;j<=*p-skip;j++){
                    assert(p[j]>0 && p[j]<m);
                    box[from].used.set(p[j]);
                }
            };
            auto p=in.data()+s[n];
            assert(*p>=1 && p[*p]==m);
            pull(n,1);
            for(int r=1;r<n;r++) if(b.used[r]) pull(r,0);
        }
    }
    vector<Front>().swap(F);
    for(auto &v:nodes)vector<U>().swap(v.data);
    cerr<<"confirm demanded "<<cpu()<<endl;
    vector<int> order;
    auto findOrMake=[&](int i,const string &s,int h){
        assert(vert.size()<INT_MAX);
        auto [it,fresh]=box[i].index.try_emplace(s,(int)vert.size());
        if(fresh)vert.push_back(State{i,h,dead,{}});
        else vert[it->second].high=max(vert[it->second].high,h);
        return it->second;
    };
    assert(vert.empty());
    findOrMake(0,string(box[0].cap.size(),char(1)),1);
    unsigned long long passed=0;
    for(int i=0;i<(int)cell.size();i++){
        auto &a=cell[i];
        Box &b=box[i];
        if(!b.index.empty()){
            assert(a.live);
            int n=nodes[a.id].z();
            // One temporary expanded vector per source tuple, full slot omitted.
            for(auto &[key,id]:b.index){
                order.push_back(id);
                B val[256]={};
                int k=0;
                for(int r=1;r<n;r++)if(b.used[r])val[r]=B(key[k++]);
                assert(k==(int)key.size());
                int h=vert[id].high;
                string t;
                for(auto [dst,q,ignored]:a.out){
                    auto &z=cell[dst];
                    Box &c=box[dst];
                    auto &s=rows[q];
                    auto in=ops[q].input.data();
                    auto p=in+s.back();
                    int d=0;
                    for(int l=1;l<*p;l++)d+=val[p[l]];
                    if(h+d+z.g<threshold)continue;
                    int j=0;
                    t.clear();
                    for(int r=1;r<int(s.size())-1;r++)if(c.used[r]){
                        p=in+s[r];
                        int v=0;
                        for(int l=*p;l>0;l--)v+=val[p[l]];
                        if(v>c.cap[j])break;
                        t.push_back(char(v));j++;
                    }
                    if(j!=(int)c.cap.size())continue;
                    int dest=findOrMake(dst,t,h+d);
                    vert[id].children.push_back({dest,q,d});
                    ++passed;
                }
                vert[id].children.shrink_to_fit();
            }
        }
        b.index.clear();vector<Branch>().swap(a.out);
    }
    vector<Box>().swap(box);
    vector<vector<uint16_t>>().swap(rows);
    assert(order.size()==vert.size());
    cerr<<"confirm forward "<<vert.size()<<" "<<passed<<" "<<cpu()<<endl;

    auto value=[](const Link &e){return e.inc+vert[e.to].gain;};
    unsigned long long count=0,edges=0,ends=0;
    for(auto it=order.rbegin();it!=order.rend();++it){
        auto &v=vert[*it];
        if(cell[v.addr].t==target){
            assert(v.high>=threshold && v.children.empty());
            v.gain=0; ++ends;
        }else{
            auto &a=v.children;
            erase_if(a,[&](const Link &e){
                return vert[e.to].gain==dead || v.high+value(e)<threshold;
            });
            a.shrink_to_fit();
            if(a.empty())continue;
            stable_sort(a.begin(),a.end(),[&](const Link &e,const Link &f){
                return value(e)>value(f);
            });
            v.gain=value(a.front());
            edges+=a.size();
        }
        ++count;
    }
    cerr<<"confirm reverse "<<count<<" "<<edges<<" ends "<<ends<<" max "<<vert[0].high+vert[0].gain<<" "<<cpu()<<endl;
}
} // namespace coorcheck
inline void lift(int threshold,int target) {
    coorcheck::build(threshold,target);
}
