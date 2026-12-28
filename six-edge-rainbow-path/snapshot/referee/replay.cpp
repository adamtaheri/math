// Independent path-mask replay, Dec 27, 2026. No shared source or input files.
// Compile with -std=c++17 -O2. Assertions must remain enabled.
#ifdef NDEBUG
#error assertions required
#endif
#include <cassert>
#include <iostream>
#include <vector>
#include <algorithm>
#include <array>
using namespace std;
using M=unsigned;
M on(int i){assert(i>=0&&i<30);return 1u<<i;}
int pop(M s){return __builtin_popcount(s);}
struct Edge {int a,b,c;};
struct Trace {M vs,cs;int last;};
int L,threshold[30];
long long events,low,cheap,banned;
int vmax,kmax,mmax;

void solve(vector<Edge> &E,int x=-1,int first=0,bool top=false) {
  int n=0,k=0;
  array<M,30> adj{},pal{};
  int colors[30][30];
  for (auto e:E) {
    assert(e.a!=e.b&&!(adj[e.a]&on(e.b))&&!(on(e.c)&(pal[e.a]|pal[e.b])));
    adj[e.a]|=on(e.b);adj[e.b]|=on(e.a);
    pal[e.a]|=on(e.c);pal[e.b]|=on(e.c);
    colors[e.a][e.b]=colors[e.b][e.a]=e.c;
    n=max(n,1+max(e.a,e.b));k=max(k,1+e.c);
  }
  assert(n<=20&&k<=20);
  using A=array<vector<Trace>,7>;
  vector<A> paths(n+1);
  for(int a=0;a<=n;a++){
    paths[a][0].push_back({on(a),0,a});
    for(int l=1;l<=(top?6:5);l++){
      for(auto z:paths[a][l-1]){
        for(M m=adj[z.last]&~z.vs;m;m&=m-1){
          int b=__builtin_ctz(m);M bit=on(colors[z.last][b]);
          if(!(bit&z.cs))paths[a][l].push_back({z.vs|on(b),z.cs|bit,b});
        }
      }
      if((l==6||(a==0&&l==L))&&!paths[a][l].empty()){assert(top);banned=1;return;}
    }
  }
  ++events;vmax=max(n,vmax);kmax=max(k,kmax);mmax=max(int(E.size()),mmax);
  // remaining colors for each pair after excluding two disjoint arms.
  auto legal=[&](int a,int b){
    M good=(on(k+1)-1)&~(pal[a]|pal[b]);
    if(a==b||(adj[a]&on(b)))return M(0);
    for(int goal:{6,L}) {
      for(int i=0;i<goal;i++)for(auto f:paths[a][i]) {
        if((f.vs&on(b))||!(good&~f.cs))continue;
        for(auto g:paths[b][goal-1-i]){
          if((goal==6||f.last==0||g.last==0)&&!(f.vs&g.vs)&&!(f.cs&g.cs))
             good&=f.cs|g.cs;
          if(!good)return M(0);
        }
      }
      if(L==6)break;
    }
    return good;
  };

  M avail[30][30]={};
  for(int a=0;a<n;a++)for(int b=a+1;b<=n;b++)
   if(x<0||x==a||x==b)avail[a][b]=avail[b][a]=legal(a,b);
  int cap[30]={};
  int best=0,s=-1;
  vector<Edge> branches;
  for(int a=0;a<n;a++)if(x<0||x==a){
    M ymask=0,cmask=0;
    vector<Edge> plan;
    bool newColor=(a==0&&x<0&&k<7);
    bool newVertex=(a==0&&x<0&&!newColor&&n<8);
    for(int b=0;b<=n;b++)if(avail[a][b]){
      ymask|=on(b);cmask|=avail[a][b];
      if(b<first||(newVertex&&b<n))continue;
      for(M m=avail[a][b];m;m&=m-1){
        int c=__builtin_ctz(m);if(!newColor||c==k)plan.push_back({a,b,c});
      }
    }
    int space=min((ymask&on(n))?100:pop(ymask),(cmask&on(k))?100:pop(cmask));
    cap[a]=pop(adj[a])+space;
    if(cap[a]<threshold[a]){low++;return;}
    if(pop(adj[a])>=threshold[a])continue;
    // Match the branching order and tie breaks for the node-count comparison.
    int priority=int(plan.size())*10+11*(pop(adj[a])-threshold[a]+1);
    if(a==0&&L==4)priority+=5000;
    else if(newColor||newVertex)priority-=5000;
    if(s<0||priority<best){best=priority;s=a;branches=plan;}
  }
  if(x<0){
    // No candidate filtering. Find the minimum slack of all nonempty subsets.
    // Adding one vertex costs its cap minus three minus the incident internal edges.
    vector<int> slack(on(n),0);
    for(M m=1;m<on(n);m++){
      int v=__builtin_ctz(m);M prev=m&(m-1);
      slack[m]=slack[prev]+cap[v]-3-pop(prev&adj[v]);
      if(slack[m]<=0){cheap++;return;}
    }
  }
  assert(s>=0);
  for(Edge e:branches){
    E.push_back(e);
    if(pop(adj[s])+1<threshold[s]&&(s!=0||x>=0))solve(E,s,e.b+1);
    else solve(E);
    E.pop_back();
  }
}
void attempt(const string &name,vector<Edge> extra,int len,int root,int special=-1,int select=-1){
  L=root;events=low=cheap=banned=0;vmax=kmax=mmax=0;
  fill_n(threshold,30,4);threshold[0]=7;
  if(special>=0)threshold[special]=6;
  for(int i=0;i<len;i++)extra.push_back({i,i+1,i});
  solve(extra,select,0,true);
  cout<<name<<' '<<events<<' '<<low<<' '<<cheap<<' '<<vmax<<' '<<kmax<<' '<<mmax<<(banned?" forbidden-seed":"")<<endl;
}
int main(){
  for(int a=2;a<6;a++)for(int b=a+1;b<6;b++)
    attempt(string("A")+to_string(a)+to_string(b),{{0,a,5},{0,b,6}},5,6,-1,0);
  for(int a=0;a<3;a++)for(int b=a+1;b<3;b++)
    attempt(string("B")+to_string(a)+to_string(b),{{4,a,4},{4,b,5}},4,5,4,4);
  for(int a=1;a<=4;a++)
    attempt(string("C")+to_string(a),{{0,5,4},{5,a,5}},4,5,5,5);
  attempt("D",{{0,1,0},{1,2,1},{1,3,2},{1,4,3},{1,5,4},{1,6,5}},0,4,1);
}

