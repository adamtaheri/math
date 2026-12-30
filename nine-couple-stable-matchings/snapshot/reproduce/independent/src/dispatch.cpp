// Separate replay with explicit incidence enumeration using ordered target slots.
#include <bits/stdc++.h>
#include <omp.h>
#include "build.hpp"
#include "checkroute.hpp"
namespace chk {
using namespace std;
using Byte=unsigned char;
using Slots=array<Byte,9>;
using Group=vector<Slots>;
static constexpr Slots id={0,1,2,3,4,5,6,7,8};
struct Layout {
  int n,m,b;
  Slots source;
  int gate[4]={};
  Slots column[8]={};
  array<Slots,4> sorted{};
  bool equalCols=false;
};
vector<vector<Layout>> layers;
void buildLayouts(){
 layers.resize(ops.size());
 int ntypes=0;
 for(size_t code=0;code<ops.size();code++){
  const string&key=ops[code].key;
  int n=key.find(char(0)),m=key.find(char(0),n+1)-n-1;
  assert(1<=n&&n<=8&&1<=m&&m<=8&&key.size()==size_t(2*n+m+2));
  Layout x{};x.n=n;x.m=m;
  int lo[9]={},hi[9]={},group[9],dest[9],nslot=0;
  for(int i=0;i<n;i++)
   for(int j=0;j<key[i];j++)group[nslot++]=i;
  assert(nslot==9);
  int start=0;
  for(int j=0;j<m;j++){
    int size=key[n+1+j]-10;
    lo[j]=start;start+=abs(size);hi[j]=start;
    if(size<0){assert(x.b==j&&x.b<4);x.gate[x.b++]=((1<<-size)-1)<<lo[j];}
  }
  assert(start==9);
  auto go=[&](auto&&self,int s,int used)->void{
    if(s==9){
      copy_n(x.column,x.b,x.sorted.begin());
      sort(x.sorted.begin(),x.sorted.begin()+x.b);
      x.equalCols=adjacent_find(x.sorted.begin(),x.sorted.begin()+x.b)!=x.sorted.begin()+x.b;
      layers[code].push_back(x);++ntypes;return;
    }
    int i=group[s];
    int mask=Byte(key[n+m+2+i]);
    bool last=(s==8||group[s+1]!=i);
    int j0=(s>0&&group[s-1]==i?dest[s-1]:0);
    for(int j=j0;j<m;j++)if((mask>>j&1)&&lo[j]<hi[j]){
      int got=used|(1<<j);
      if(last&&got!=mask)continue;
      dest[s]=j;x.source[lo[j]++]=s;x.column[j][i]++;
      self(self,s+1,last?0:got);
      x.column[j][i]--;--lo[j];
    }
  };
  go(go,0,0);
  assert(!layers[code].empty());
 }
 cerr<<"layouts "<<ntypes<<" "<<cpu()<<endl;
}
thread_local Group groups[37];
// Keep the lexicographically largest sorted list of columns, comparing
// old groups from lowest index to highest, unlike the primary traversal.
bool representative(const Layout& x,int d){
 const auto &prev=groups[d];auto &next=groups[d+x.b];
 if(prev.size()==1&&!x.equalCols){next.assign(1,id);return true;}
 next.clear();
 for(const Slots &p:prev){
    Slots moved[8]={};
    for(int j=0;j<x.m;++j)for(int i=0;i<x.n;++i)moved[j][p[i]]=x.column[j][i];
    array<Slots,4> key{};
    copy_n(moved,x.b,key.begin());sort(key.begin(),key.begin()+x.b);
    if(key>x.sorted)return false;
    if(key<x.sorted)continue;
    Slots q=id;
    auto assign=[&](auto&&self,int j,int seen)->void{
      if(j==x.m){next.push_back(q);return;}
      for(int k=0;k<x.m;k++)if((j<x.b)==(k<x.b)&&!(seen>>k&1)&&x.column[k]==moved[j]){
        q[j]=k;self(self,j+1,seen|(1<<k));
      }
    };
    assign(assign,0,0);
 }
 sort(next.begin(),next.end());
 next.erase(unique(next.begin(),next.end()),next.end());
 assert(!next.empty()&&next.front()==id);
 return true;
}
struct Record{int vertex,score,len;Slots current;Group active;vector<int> prefix;};
vector<Record> todo;
struct Stats{unsigned long long probes,viable,found;int maxscore;};
thread_local Stats calls;
thread_local int masks[36];
int depthCut;
template<bool build>
void walk(int v,int score,int d,const Slots& order){
 const auto&s=vert[v];const int t=cell[s.addr].t;
 if constexpr(build){
   if(t>=depthCut||t==cost_limit){
     todo.push_back({v,score,d,order,groups[d],vector<int>(masks,masks+d)});return;
   }
 }else{
   calls.viable++;
   if(t==cost_limit){calls.found++;calls.maxscore=max(calls.maxscore,score);return;}
 }
 for(const auto &e:s.children){
   if(vert[e.to].gain+score+e.inc<goal)break;
   for(const auto &x:layers[e.op]){
     assert(d+x.b<=36);
     if(!representative(x,d))continue;
     Slots u;
     for(int i=0;i<9;i++)u[i]=order[x.source[i]];
     for(int b=0;b<x.b;b++){
       int m=0;
       for(int z=x.gate[b];z;z&=z-1)m|=1<<u[__builtin_ctz(z)];
       masks[d+b]=m;
     }
     if constexpr(!build){
       calls.probes++;
       if(!routing::extend(d,d+x.b,masks))continue;
     }
     walk<build>(e.to,score+e.inc,d+x.b,u);
   }
 }
}
int run(int argc,char**argv){
 assert(argc==5);
 int target=atoi(argv[2]),nthread=atoi(argv[4]);depthCut=atoi(argv[3]);
 lift(atoi(argv[1]),target);assert(cost_limit==target&&goal==atoi(argv[1]));
 buildLayouts();
 groups[0]={id};
 walk<true>(0,1,0,id);
 cerr<<"jobs "<<todo.size()<<" "<<cpu()<<endl;
 vector<Stats> jobs(todo.size());int done=0;
#pragma omp parallel num_threads(nthread)
 {
   routing::seed();
#pragma omp for schedule(dynamic,1)
   for(int j=0;j<(int)todo.size();j++){
    auto& q=todo[j];
    copy(q.prefix.begin(),q.prefix.end(),masks);groups[q.len]=q.active;calls={};calls.probes=1;
    if(routing::extend(0,q.len,masks))walk<false>(q.vertex,q.score,q.len,q.current);
    jobs[j]=calls;
#pragma omp critical
    {
     cout<<j<<" "<<q.vertex<<" "<<q.score<<" "<<calls.probes<<" "<<calls.viable<<" 0 "<<calls.found<<" "<<calls.maxscore<<"\n";
     if(++done%500==0){cout.flush();cerr<<"step "<<done<<" "<<cpu()<<endl;}
    }
   }
 }
 cout.flush();assert(cout&&done==(int)todo.size());
 Stats total{};
 for(auto &q:jobs){
   assert(q.probes>0);
   total.probes+=q.probes;total.viable+=q.viable;total.found+=q.found;total.maxscore=max(total.maxscore,q.maxscore);
 }
 cerr<<"complete "<<goal<<" "<<target<<" "<<done<<" "<<total.probes<<" "<<total.viable<<" 0 "<<total.found<<" "<<total.maxscore<<" "<<cpu()<<endl;
 return total.maxscore>420?1:0;
}
}
int main(int argc,char**argv){return chk::run(argc,argv);}
