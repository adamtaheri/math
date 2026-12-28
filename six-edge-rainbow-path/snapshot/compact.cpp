// Rebuild compact-finalA.txt through compact-finalD.txt in the current directory.
// g++ -O3 -std=c++17 compact.cpp -o compact
// ./compact               (or ./compact A for just the largest proof)
//
// This generator is untrusted. The Lean checker checks every row, every
// required extension and every path witness in the final certificate.
// The goal of the optimizer is only to find a short valid proof.
//
// A starts at the high endpoint of the five-edge path. B starts at
// the high endpoint of the four-edge path, with degree at least six
// at its far end. C takes the five-edge path with the high vertex in
// the second position. D begins with a high vertex and one neighbor
// of degree at least six, and forbids a four-edge path from the root.
//
// 1. Space walks all paths with at most one missing edge, using sets of
//    possible colors for the missing step. This gives fast heuristic costs.
// 2. State searches for degree or deletion covers. Otherwise it picks a
//    deficient vertex and an inexpensive set of uncovered extensions.
// 3. solve memoizes plans and tries alternative pivots and covers, pruning
//    attempts that cannot beat the incumbent and capping speculative work.
// 4. visit expands the resulting plan without any heuristic pruning. It
//    produces a concrete path witness or a recursive proof for every branch.
#include <ctime>
#include <unordered_map>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
#include <fstream>
using namespace std;
using U=unsigned;
U bit(int x){return 1U<<x;}
int pop(U x){return __builtin_popcount(x);}
void require(bool v){if(!v){cerr<<"generation error\n";exit(1);}}
constexpr int N=24;
int ix(U x){return __builtin_ctz(x);}
#define BITS(i,b) for(U j_##i=(b), i=0; j_##i && (i=ix(j_##i),1); j_##i&=j_##i-1)
#define FOR(i,n) for(int i=0;i<(n);i++)

struct Edge{unsigned char y,c;};
struct Graph{
 int n=0,k=0,degree[N]={};
 U nb[N]={},used[N]={};
 Edge adj[N][N]={};
 void add(int x,int y,int c){
  require(max({x,y,c})<N-1 && x!=y && !(nb[x]&bit(y)) && !((used[x]|used[y])&bit(c)));
  adj[x][degree[x]++]={(unsigned char)y,(unsigned char)c};adj[y][degree[y]++]={(unsigned char)x,(unsigned char)c};
  nb[x]|=bit(y);nb[y]|=bit(x);used[x]|=bit(c);used[y]|=bit(c);
  n=max({n,x+1,y+1});k=max(k,c+1);
 }
};
int L,sp;
int need(int x){return x==0?7:x==sp?6:4;}
struct Path{int len=0, p[7];};
bool arm(const Graph& g,int x,int t,U vis,U cs,Path& p){
 p.p[p.len++]=x;
 if(!t)return true;
 for(int i=0;i<g.degree[x];i++){
  auto [y,c]=g.adj[x][i];
  if(!(vis&bit(y)) && !(cs&bit(c)) && arm(g,y,t-1,vis|bit(y),cs|bit(c),p))return true;
 }
 --p.len;return false;
}
bool split(const Graph& g,int left,int right,int t,U v,U a,bool rooted,Path& p){
 p.p[p.len++]=left;
 int i=p.len;
 if((!rooted||left==0) && arm(g,right,t,v,a,p)){
  reverse(p.p,p.p+i);return true;
 }
 if(t && !(rooted && (v&1)))for(int j=0;j<g.degree[left];j++){
  auto [y,c]=g.adj[left][j];
  if(!(v&bit(y))&&!(a&bit(c))&&split(g,y,right,t-1,v|bit(y),a|bit(c),rooted,p))return true;
 }
 --p.len;return false;
}
bool witness(const Graph& g,int x,int y,int c,Path& p){
 U v=bit(x)|bit(y);
 return (L<6 && (split(g,x,y,L-1,v,bit(c),true,p)||split(g,y,x,L-1,v,bit(c),true,p)))||
        split(g,x,y,5,v,bit(c),false,p);
}
struct Row {
 int x; U Y,C;
 int cost()const{return pop(Y)+pop(C);}
};

struct Space {
 U cand[N][N]={},free[N][N]={};
 int base[N]={};
 // Enumerate all forward paths with at most one gap in the known graph.
 void walk(const Graph& g,int v,int rem,U verts,U colors,U* hole){
  if(hole && !(*hole&~colors))return;
  if(!rem){require(hole!=nullptr);*hole&=colors;return;}
  FOR(i,g.degree[v]){
    auto [w,c]=g.adj[v][i]; if((verts&bit(w))||(colors&bit(c)))continue;
    walk(g,w,rem-1,verts|bit(w),colors|bit(c),hole);
  }
  if(!hole)BITS(z,(bit(g.n+(rem==1))-1)&~(g.nb[v]|verts)){
    if(!(free[v][z]&~colors))continue;
    if(rem==1)free[v][z]&=colors;
    else walk(g,z,rem-1,verts|bit(z),colors,&free[v][z]);
    free[z][v]=free[v][z];
  }
 }
 explicit Space(const Graph& g){
  FOR(x,g.n)FOR(y,g.n+1) if(x!=y&&!(g.nb[x]&bit(y))){
    cand[x][y]=free[x][y]=(bit(g.k+1)-1)&~(g.used[x]|g.used[y]);
  }
  FOR(i,g.n)walk(g,i,i==0?L:6,bit(i),0,nullptr);
  FOR(x,g.n)FOR(y,g.n+1)base[x]+=pop(cand[x][y]);
 }
 int count(const Graph& g,Row r)const{
  int s=0; FOR(y,g.n+1)if(!(r.Y&bit(y)))s+=pop(cand[r.x][y]&~r.C);
  return s;
 }
};
struct Cost{
 int e=9999;
 Row row;
 int f=9999;
};
constexpr int fh=100,wnew=180,wcol=80;
// A static policy for the initial proof and for tentative alternatives.
struct State {
 const Graph& g;
 Space S;
 Cost caps[N],choice[N];
 vector<Row> ans;
 bool terminal=false;
 int cost=99999999;
 State(const Graph& g):g(g),S(g){}
 void minimize(Row r){
   int x=r.x,d=r.cost();
   Cost& cap=caps[x];
   if(d>cap.e)return;
   FOR(y,g.n+1)if(!(r.Y&bit(y))&&(S.free[x][y]&~r.C)){
     if(d==cap.e)return;
     int c=ix(S.free[x][y]&~r.C);
     if(c<g.k)minimize({x,r.Y,r.C|bit(c)});
     if(y<g.n)minimize({x,r.Y|bit(y),r.C});
     return;
   }
   int f=S.count(g,r);
   if(d<cap.e||f<cap.f)cap={d,r,f};
 }
 void choose(Row r,int count,int lo){
   int x=r.x,a=0,fr=0,b=0,c=0; U cs=0;
   FOR(y,g.n+1)if(!(r.Y&bit(y))){
     U m=S.free[x][y]&~r.C;
     a+=pop(m); if(y==g.n)b+=pop(m);if(m&bit(g.k))++c;
     fr+=pop(S.cand[x][y]&~r.C);
     cs|=m;
   }
   int key=a*fh+fr+b*wnew+c*wcol;
   if(key<choice[x].e)choice[x]={key,r,fr};
   if(!count||!a)return;
   for(int z=lo;z<g.k;z++)if(cs&bit(z))choose({x,r.Y,r.C|bit(z)},count-1,z+1);
   for(int y=max(0,lo-g.k);y<g.n;y++)if(!(r.Y&bit(y)) && (S.free[x][y]&~r.C))
    choose({x,r.Y|bit(y),r.C},count-1,g.k+y+1);
 }
 void diagnose(){
   U pool=0;
   FOR(x,g.n) {
      if(S.free[x][g.n]&bit(g.k))continue;
      minimize({x,g.nb[x],0});
      if(caps[x].e<need(x)){
        if(caps[x].f<cost)cost=caps[x].f,ans={caps[x].row};
        terminal=true;
      }
      if(caps[x].e<=g.degree[x]+3)pool|=bit(x);
   }
   if(terminal)return;
   for(U s=pool;s;s=(s-1)&pool){
    int gap=0,f=0;
    BITS(i,s){gap+=2*(caps[i].e-3)-pop(g.nb[i]&s);f+=caps[i].f;}
    if(gap<=0&&f<cost){
      ans.clear();BITS(i,s)ans.push_back(caps[i].row);
      cost=f;terminal=true;
    }
   }
 }
 void plan(){
   diagnose(); if(terminal)return;
   FOR(x,g.n)if(g.degree[x]<need(x)){
     int deficit=need(x)-g.degree[x];
     choose({x,g.nb[x],0},deficit-1,0);
     int val=choice[x].e;
     if(L==4&&x==0)val+=100000;
     if(val<cost)ans={choice[x].row},cost=val;
   }
   require(!ans.empty());
 }
};

using Rows=vector<Row>;
// Preserve the seed, sort later vertices, then name colors by first use.
struct Rename {
 int V[N],A[N],C[N],B[N];
 string id;
 Rename(const Graph& g){
   FOR(x,g.n)V[x]=A[x]=x;
   FOR(i,g.k)C[i]=-1;
   unsigned char mat[N][N]={};
   FOR(x,g.n)FOR(i,g.degree[x]) {
      auto [y,c]=g.adj[x][i];mat[x][y]=c+1;
   }
   int fixed=L==6?6:sp==4?5:sp==5?6:2;
   if(g.n>fixed) {
     sort(A+fixed,A+g.n,[&](int x,int y){
       FOR(i,fixed)if(mat[x][i]!=mat[y][i])return mat[x][i]<mat[y][i];
       if(g.degree[x]!=g.degree[y])return g.degree[x]<g.degree[y];
       if(g.used[x]!=g.used[y])return g.used[x]<g.used[y];
       return x<y;
     });
     FOR(i,g.n)V[A[i]]=i;
   }
   int k=0;
   FOR(x,g.n)for(int y=x+1;y<g.n;y++){
     int q=mat[A[x]][A[y]];
     if(!q)continue;
     if(C[q-1]<0){B[k]=q-1;C[q-1]=k++;}
     id.push_back(x);id.push_back(y);id.push_back(C[q-1]);
   }
   require(k==g.k);
 }
 static U map(U m,const int* perm){
   U r=0;BITS(i,m)r|=bit(perm[i]);return r;
 }
 Rows change(Rows r,bool invert)const{
   const int* a=invert?A:V;
   const int* b=invert?B:C;
   for(Row& v:r)v={a[v.x],map(v.Y,a),map(v.C,b)};
   return r;
 }
};
constexpr int INF=100000000;
struct Entry{
 Rows rows;
 int cost=INF, tried=0, round=-1;
 bool closed=false;
};
unordered_map<string,Entry> table;
long long evals, calls, hits;
int roundID=0;
constexpr int top=14, maxevals=550000, stopdepth=19, limitDepth=25;
// Vary the covers and pivots of deficient vertices. A row with spare
// capacity can also cover additional, otherwise expensive path witnesses.
struct Opt{
 const Graph& g;
 State s;
 vector<pair<int,Row>> picks;
 Opt(const Graph& g):g(g),s(g){}
 int improveRows(Rows& ans,int budget){
   int count=0;
   for(auto r:ans)count+=s.S.count(g,r);
   while(budget--){
     int gain=0,idx=0;U Y=0,C=0;
     FOR(i,int(ans.size())){
       Row r=ans[i]; int x=r.x;
       int cc[N]={};
       BITS(y,(bit(g.n+1)-1)&~r.Y){
         U m=s.S.cand[x][y]&~r.C;
         if((int)y<g.n&&pop(m)>gain)idx=i,Y=bit(y),C=0,gain=pop(m);
         BITS(z,m)if((int)z<g.k && ++cc[z]>gain)idx=i,Y=0,C=bit(z),gain=cc[z];
       }
     }
     if(!gain)break;
     count-=gain;ans[idx].Y|=Y;ans[idx].C|=C;
   }
   return count;
 }
 int trim(Rows& r){
   if(r.size()==1)return improveRows(r,need(r[0].x)-1-r[0].cost());
   int gap=0;U group=0;
   for(auto u:r)group|=bit(u.x);
   for(auto u:r)gap+=pop(g.nb[u.x]&group)-2*(u.cost()-3);
   return improveRows(r,gap/2);
 }
 void offers(Row r,int count,int start,int bound){
   int a=0,b=0,c=0;U cs=0;
   FOR(y,g.n+1)if(!(r.Y&bit(y))){
     U m=s.S.free[r.x][y]&~r.C;
     a+=pop(m); if(y==g.n)b+=pop(m); if(m&bit(g.k))++c;
     cs|=m;
   }
   if(!count || !a) {
      int physical=s.S.count(g,r);
      int score=a*fh+b*wnew+c*wcol+physical;
      if(score<bound && (!picks.size()||score<=30000))picks.emplace_back(score,r);
      return;
   }
   for(int c=start;c<g.k;c++)if(cs&bit(c))offers({r.x,r.Y,r.C|bit(c)},count-1,c+1,bound);
   for(int y=max(0,start-g.k);y<g.n;y++)if(!(r.Y&bit(y)) && (s.S.free[r.x][y]&~r.C))
      offers({r.x,r.Y|bit(y),r.C},count-1,g.k+y+1,bound);
 }
 void alternatives(int bound){
   FOR(x,g.n)if(g.degree[x]<need(x)&&!(L==4&&x==0))
     offers({x,g.nb[x],0},need(x)-1-g.degree[x],0,bound);
   stable_sort(picks.begin(),picks.end(),[](auto& a,auto& b){return a.first<b.first;});
 }
};
bool same(const Rows& a,Row b){return a.size()==1&&a[0].x==b.x&&a[0].Y==b.Y&&a[0].C==b.C;}
int secondary=0;
// A finite cost means that a complete plan was found. INF declines a
// speculative alternative. Only a finite root produces a certificate.
int solve(const Graph& g,int depth,int limit,bool optimize){
 ++calls;
 if(depth>limitDepth||g.n>21||g.k>21)return INF;
 Rename ren(g);
 Entry& e=table[ren.id];
 if(e.closed||e.round==roundID||(e.cost!=INF&&!optimize)||(!optimize&&limit<=e.tried))return e.cost;
 if(evals>=maxevals)return e.cost;
 ++evals;
 Opt q(g);
 q.s.plan();
 if(q.s.terminal) {
    e.closed=true;
    e.cost=q.trim(q.s.ans)+1;
    e.rows=ren.change(q.s.ans,false);
    return e.cost;
 }
 if(optimize)e.round=roundID;
 Rows current=(e.cost==INF?q.s.ans:ren.change(e.rows,true));
 int maxval=min(limit,e.cost);
 auto tryRow=[&](Row r,bool deep){
   int result=1;
   int x=r.x;
   U avail[N]={};
   FOR(y,g.n+1)if(!(r.Y&bit(y))){
     U m=q.s.S.cand[x][y]&~r.C;
     avail[y]=m&q.s.S.free[x][y];result+=pop(m&~avail[y]);
   }
   if(result>=maxval)return;
   // Visit unseen targets first and stop as soon as the incumbent wins.
   for(int y=g.n;y>=0;--y){
      BITS(z,avail[y]){
        Graph c=g;c.add(x,y,z);
        int zc=solve(c,depth+1,maxval-result,deep);
        if(zc>=maxval-result)return;
        result+=zc;
      }
   }
   if(result<maxval) {
      maxval=result;e.cost=result;e.rows=ren.change({r},false);++hits;
   }
 };
 tryRow(current[0],optimize);
 if(optimize&&depth<stopdepth&&evals<maxevals){
   q.alternatives(q.s.cost*3+1000);
   int cnt=0;
   for(auto [_,r]:q.picks){
      if(same(current,r))continue;
      // In selected rounds also optimize promising alternative subtrees.
      if(!secondary && roundID>=3 && roundID<=9 && maxval>=160 && cnt<9){
        ++secondary;
        tryRow(r,true);
        --secondary;
      } else tryRow(r,false);
      if(++cnt>=(secondary?5:top))break;
   }
 }
 if(e.cost==INF)e.tried=max(e.tried,limit);
 return e.cost;
}
Rows decision(const Graph& g) {
 Rename ren(g);
 auto it=table.find(ren.id);
 if(it==table.end()||it->second.cost==INF){cerr<<"missing decision\n";exit(1);}
 return ren.change(it->second.rows,true);
}
long long nodes,leaves;int maxdepth;
string bytes;
void emit(int x){require(0<=x && x<26);bytes.push_back('A'+x);}
void mask(U x){emit(pop(x));while(x){emit(__builtin_ctz(x));x&=x-1;}}
void visit(const Graph& g,int depth){
 require(g.n<=15&&g.k<=15&&depth<28 && ++nodes<1200000);
 maxdepth=max(maxdepth,depth);
 auto rows=decision(g);
 // Check the row format against the actual vertex and color labels.
 U group=0;
 int cost=0,arcs=0;
 bool shortRow=false;
 require(!rows.empty());
 for(auto r:rows){
   require(r.x>=0&&r.x<g.n&&!(group&bit(r.x)));
   require(r.Y<bit(g.n)&&r.C<bit(g.k)&&!(g.nb[r.x]&~r.Y));
   group|=bit(r.x);
   cost+=r.cost();
   shortRow=shortRow||r.cost()<need(r.x);
 }
 for(auto r:rows)arcs+=pop(g.nb[r.x]&group);
 require(shortRow||2*cost<=6*pop(group)+arcs);
 emit(rows.size());
 for(auto r:rows){emit(r.x);mask(r.Y);mask(r.C);}
 for(auto [x,Y,C]:rows)for(int y=0;y<=g.n;y++)if(x!=y&&!(Y&bit(y)))
   for(int c=0;c<=g.k;c++)if(!((C|g.used[x]|g.used[y])&bit(c))){
      Path p;
      if(witness(g,x,y,c,p)){
       ++leaves;emit(0);emit(p.len);for(int i=0;i<p.len;i++)emit(p.p[i]);
      }else{
       Graph child=g;child.add(x,y,c);visit(child,depth+1);
      }
   }
}
int main(int argc,char**argv){
 string cases=argc>=2?argv[1]:"ABCD";
 constexpr int rounds=11;
 for(char mode:cases){
  require(mode>='A' && mode<='D');
  Graph g;
  if(mode=='D')g.add(0,1,0);
  else {
    for(int i=0;i<(mode=='A'?5:4);i++)g.add(i,i+1,i);
    if(mode=='C')g.add(5,0,4);
  }
  L=mode=='A'?6:mode=='D'?4:5;sp=mode=='A'?0:mode=='B'?4:mode=='C'?5:1;
  table.clear();table.reserve(100000);evals=calls=hits=0;
  for(roundID=0;roundID<=rounds;roundID++){
    int val=solve(g,0,INF,roundID>0);
    if(mode=='A')cerr<<"round="<<roundID<<" val="<<val<<" time="<<double(clock())/CLOCKS_PER_SEC<<" evals="<<evals<<" calls="<<calls<<" hits="<<hits<<endl;
    require(val<INF);
    if(evals>=maxevals)break;
  }
  nodes=leaves=maxdepth=0;bytes.clear();visit(g,0);

  ofstream out(string("compact-final")+mode+".txt",ios::binary);
  out<<bytes;
  out.close();
  require(bool(out));
  cout<<mode<<"  nodes="<<nodes<<"  forbidden="<<leaves<<"  depth="<<maxdepth<<" bytes="<<bytes.size()<<endl;
 }
}

