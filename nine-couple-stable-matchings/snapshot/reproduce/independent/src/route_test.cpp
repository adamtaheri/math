#include "checkroute.hpp"
#include <iostream>
#include <set>
#include <random>
#include <numeric>
using namespace std;
using bits=__uint128_t;
using matrices=set<bits>;
bits tr(bits x){
    bits t=0;
    for(int i=0;i<9;i++)for(int j=0;j<9;j++)if((x>>(i*9+j))&1)t|=bits(1)<<(j*9+i);
    return t;
}
matrices step(matrices const &old,int mask){
    vector<int> c;
    for(int i=0;i<9;i++)if(mask>>i&1)c.push_back(i);
    auto vertices=c,q=c;
    matrices out;
    int p[9],r[9];
    iota(p,p+9,0);iota(r,r+9,0);
    do {
        for(int i=0;i<int(c.size());++i)p[c[i]]=c[(i+1)%c.size()];
        for(auto b:old){
            bool valid=true;
            for(auto i:c)if((b>>(i*9+p[i]))&1)valid=false;
            if(!valid)continue;
            do {
                for(int i=0;i<int(q.size());++i)r[vertices[i]]=q[i];
                bits v=0;
                for(int i=0;i<9;++i)for(int j=0;j<9;++j)if(i!=j && (r[i]==p[r[j]] || ((b>>(9*r[i]+p[r[j]]))&1)))v|=bits(1)<<(9*i+j);
                out.insert(min(v,tr(v)));
            }while(next_permutation(q.begin(),q.end()));
        }
    }while(next_permutation(c.begin()+1,c.end()));
    return out;
}
int checks=0;
void verify(matrices const &s,int* masks,int l,int r){
    bool ok=routing::extend(l,r,masks);
    assert(ok==!s.empty());
    if(ok){
        matrices t;
        for(auto x:routing::stack.level[r]){
            assert(x.t==tr(x.b)&&x.b<=x.t);
            t.insert(x.b);
        }
        assert(s==t);
    }
    checks++;
}
int main(){
    routing::seed();
    routing::stack.epoch=~0u-1;
    mt19937 rng(632);
    for(int t=0;t<260;++t){
        matrices s{0};int a[40],d=0;
        for(int l=0;l<10 && s.size()<=200 && !s.empty();++l){
            int ix[9];iota(ix,ix+9,0);
            shuffle(ix,ix+9,rng);
            int k=(rng()%5==0 && s.size()<30)?3:2;
            if(l==0&&t<20)k=4+(t==1);
            int count=(k==2?1+rng()%4:1);
            int before=d;
            for(int j=0;j<count;++j){
                int mask=0;for(int i=0;i<k;++i)mask|=1<<ix[j*k+i];
                a[d++]=mask;
                s=step(s,mask);
            }
            verify(s,a,before,d);
            if(l && l%3==1)verify(s,a,0,d);
        }
    }
    int a[]={511};
    assert(routing::extend(0,1,a));
    matrices unique;
    for(auto x:routing::stack.level[1])unique.insert(x.b);
    assert(unique.size()==20160);
    cout << checks <<" exact set comparisons passed. 9-cycle seed has "<<unique.size()<<" transpose orbits.\n";
}
