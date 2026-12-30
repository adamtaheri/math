#include "core.hpp"
template<int W>struct Reg{typedef U type __attribute__((vector_size(2*W)));};
template<int W>void push(int id,int t,int first,int last){
 auto &x=nodes[id];
 if(t+W<=x.first||last<=first)return;
 using T=typename Reg<W>::type; T best,srcfull;
 memcpy(&best,gain[id].data()+t,sizeof(T));memcpy(&srcfull,x.full()+t,sizeof(T));
 bool any=false;for(int k=0;k<W;k++)if(srcfull[k])any=true;
 if(!any)return;
 auto*d=x.data.data()+t;
 for(int j=first;j<last;j++){
   auto e=x.arcs[j];auto& y=nodes[e.to];auto&o=ops[e.map];
   auto*p=o.input.data()+o.last;
   assert(p[*p]==x.z());
   T v;memcpy(&v,gain[e.to].data()+t+y.cost,sizeof(T));
   for(int k=1;k<*p;k++){
     T z;memcpy(&z,d+STRIDE*p[k],sizeof(T));v+=z;
   }
   if(t+W-1+9>72)for(int k=0;k<W;k++)if(t+k+y.cost>72)v[k]=0;
   best=(v>best?v:best);
 }
 memcpy(gain[id].data()+t,&best,sizeof(T));
}
int main(){
 load();
 for(int t=70;t>=0;t-=2){
    for(int i=0;i<(int)nodes.size();i++){
      auto&x=nodes[i];if(x.first>t+1)continue;
      if(t%8==6)push<8>(i,t-6,x.off8,x.arcs.size());
      if(t%4==2)push<4>(i,t-2,x.off4,x.off8);
      push<2>(i,t,0,x.off4);
    }
    for(int s=t;s<t+2;s++){
       int hi=0;array<int,5>cnt{};
       for(int i=0;i<(int)nodes.size();i++){
          auto&x=nodes[i];if(x.first>s||!x.full()[s])continue;
          int m=x.full()[s]+gain[i][s];hi=max(hi,m);
          for(int j=0;j<5;j++)cnt[j]+=m>420+j*20;
       }
       cerr<<"reverse "<<s<<" "<<hi;
       for(auto j:cnt)cerr<<" "<<j;
       cerr<<" "<<cpu()<<endl;
    }
 }
 ofstream f("cost.bin",ios::binary);f.write((char*)gain.data(),gain.size()*sizeof(G));f.close();assert(f);
}
