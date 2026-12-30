// Pre-enumerate every concrete partition of group sizes realizing the saved incidences.
// Each old group is a set of ports with the same source. Order within it is immaterial.
struct Wiring{
 int n=0;
 B seq[9]={}; // marked groups precede unmarked groups in signed order
 int r[10]={};
};
vector<vector<Wiring>> wire;
void precalc(){
 wire.resize(ops.size());
 for(int idx=0;idx<(int)ops.size();idx++){
  auto &key=ops[idx].key;
  int m=key.find(char(0)),n=key.find(char(0),m+1)-m-1;
  assert(m>=1&&m<=8&&n>=1&&n<=8&&key.size()==2*m+2+n);
  int source[9]={},need[9]={},use[9]={};Wiring a;
  int total=0;
  for(int i=0;i<m;i++){source[i]=total;total+=B(key[i]);}
  assert(total==9);
  for(int j=0;j<n;j++){
    int s=int(key[m+1+j])-10;
    if(s<0){assert(j==a.n);++a.n;}
    need[j]=abs(s);a.r[j+1]=a.r[j]+need[j];
  }
  assert(a.r[n]==9);
  auto rec=[&](auto self,int i,int dest,int left,int port)->void{
    if(!dest){
      if(left)return;
      if(i+1<m)self(self,i+1,B(key[m+n+3+i]),key[i+1],source[i+1]);
      else wire[idx].push_back(a);
      return;
    }
    int j=low(dest),rest=dest&(dest-1);
    for(int l=1;l<=min(need[j]-use[j],left-pc(rest));l++){
      if(!rest&&l!=left)continue;
      for(int h=0;h<l;h++)a.seq[a.r[j]+use[j]+h]=port+h;
      use[j]+=l;self(self,i,rest,left-l,port+l);use[j]-=l;
    }
  };
  rec(rec,0,B(key[m+n+2]),key[0],0);
  assert(!wire[idx].empty());
 }
 for(auto &s:Gs)sort(s.edges.begin(),s.edges.end(),[](auto x,auto y){return Gs[x.to].g+x.d>Gs[y.to].g+y.d;});
}
struct Step{int k,port[9];};
struct Ports{B p[9];};
thread_local Step steps[37];
thread_local int msteps;
#include "norm.hpp"
Ports applyWire(const Wiring&a,Ports old){
 Ports w{};
 for(int k=0;k<9;k++)w.p[k]=old.p[a.seq[k]];
 for(int j=0;j<a.n;j++){
  Step &s=steps[msteps++];s.k=a.r[j+1]-a.r[j];assert(msteps<=36);
  for(int i=0;i<s.k;i++)s.port[i]=w.p[a.r[j]+i];
 }
 return w;
}
