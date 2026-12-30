// Direct exhaustive enumeration of nonreturning 5-wire histories, no equivalence pruning.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
using A=std::array<int,5>;
using H=std::array<int,32>;
int best=0;
long long calls=0;
void extend(A token,A seen,const H& h){
 ++calls;
 best=std::max(best,h[31]);
 for(int e=3;e<32;e++){
    int k=__builtin_popcount(e); if(k<2)continue;
    A p{};int used=0;
    for(int a=0;a<5;a++)if(e>>a&1)p[used++]=a;
    do{
       A t=token,w=seen;
       bool ok=true;
       for(int i=0;i<k;i++){
          int x=p[i],v=token[p[(i+1)%k]];
          if(seen[x]&v){ok=false;break;}
          t[x]=v;w[x]|=v;
       }
       if(!ok)continue;
       H y;
       for(int d=0;d<32;d++)y[d]=h[d&~e]+((e&~d)?0:h[d]);
       extend(t,w,y);
    }while(std::next_permutation(p.begin()+1,p.begin()+k));
 }
}
int main(){
 A id={1,2,4,8,16};H h;h.fill(1);extend(id,id,h);
 printf("nonreturning histories %lld, maximum ideal count %d\n",calls,best);
 assert(best==16);
}
