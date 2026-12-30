#include "cut.hpp"
using Vec = vector<uint16_t>;
struct Incoming{int src,op;};
struct Front {
 vector<Incoming> prev;
 vector<Vec> f;
 long long trials=0;
};
vector<Front> F;
int cost_limit;
long long extensions=0;
int maxsize=0;
void exactcut(int threshold,int limit){
 cost_limit=limit; load();cut(threshold);
 for(auto& a:cell)if(a.t>limit)a.live=false;
 // Recompute continuation gains for exact-cost endings. A vertex
 // at cost < limit has to use some outgoing edge.
 int num=0,links=0;
 for(int j=cell.size()-1;j>=0;j--){
   auto&a=cell[j]; if(!a.live)continue;
   int w=0,hi=0;
   for(auto e:a.out){
     auto&b=cell[e.to]; if(!b.live)continue;
     int v=score(a.id,a.t,{unsigned(b.id),unsigned(e.op)});
     if(v<goal)continue;
     hi=max(hi,v-a.m);a.out[w++]=e;
   }
   a.out.resize(w);gain[a.id][a.t]=a.g=hi;
   if((!w&&a.t<limit)||a.m+hi<goal){a.live=false;continue;}
   links+=w;num++;
 }
 cerr<<"exactcut "<<num<<" "<<links<<" "<<cpu()<<endl;
 F.resize(cell.size());
 for(int j=0;j<(int)cell.size();j++){
   auto&a=cell[j];if(!a.live)continue;
   for(auto e:a.out)F[e.to].prev.push_back({j,e.op});
 }
}
inline bool dominates(const Vec&x,const Vec&y){
 if(x.back()<y.back())return false;
 for(int k=x.size()-2;k>0;k--)if(x[k]<y[k])return false;
 return true;
}
void insert(vector<Vec>& f,Vec&& a){
 for(auto&b:f)if(dominates(b,a))return;
 int w=0;
 for(int i=0;i<(int)f.size();i++)if(!dominates(a,f[i])){
   if(w!=i)f[w]=move(f[i]);w++;
 }
 f.resize(w);f.push_back(move(a));
}
Vec trans(const Vec& x,int dest,int op){
 auto&v=cell[dest];auto&n=nodes[v.id];
 Vec result(n.z()+1,0);
 auto* p=ops[op].input.data();
 for(int k=1;k<=n.z();k++){
    int r=*p++,s=0;while(r--)s+=x[*p++];
    result[k]=min(s,int(n.data[k*STRIDE+v.t]));
 }
 return result;
}
void forward(){
 F[0].f.push_back({0,1,1});int lastT=0,peak=0;
 int n=0,edges=0,fin=0,upper=0;long long sum=0;
 for(int j=0;j<(int)cell.size();j++){
    auto&a=cell[j];if(!a.live)continue;
    if(a.t!=lastT){
       cerr<<"front "<<lastT<<" "<<n<<" "<<edges<<" "<<sum<<" "<<peak<<" "<<extensions<<" "<<cpu()<<endl;
       lastT=a.t;peak=0;n=0;edges=0;sum=0;
    }
    auto&f=F[j];int k=0;
    for(auto e:f.prev){
      bool live=false;
      auto&b=cell[e.src];
      for(auto&x:F[e.src].f){
        auto y=trans(x,j,e.op);extensions++;
        if(y.back()+a.g<goal)continue;
        live=true;insert(f.f,move(y));
      }
      if(live)f.prev[k++]=e;
    }
    f.prev.resize(k);edges+=k;
    if(f.f.empty()){a.live=false;continue;}
    sum+=f.f.size();peak=max(peak,(int)f.f.size());n++;
    if(a.t==cost_limit){
      fin++;
      for(auto&v:f.f)upper=max(upper,(int)v.back());
    }
 }
 cerr<<"done "<<fin<<" "<<upper<<" "<<extensions<<" "<<peak<<" "<<cpu()<<endl;
}
