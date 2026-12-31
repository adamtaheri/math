// Read the final graph only. No candidate-specific state tables or external graph libraries.
// Exhaust all actual maximum 11-subsets in two disks, with no signature compression.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
#include <utility>
using namespace std;
constexpr int N=267;
using Mask=uint64_t;
using Edge=pair<int,int>;
static bool adj[N][N]{};
static int parent[N]{};
[[noreturn]] void fail(const char* msg){cerr<<msg<<"\n";exit(1);}
int root(int u){while(parent[u]!=u)u=parent[u];return u;}
bool join(int u,int v){
    u=root(u);v=root(v);
    if(u==v)return false;
    parent[u]=v;return true;
}
bool forest(Mask S,int n,const vector<Edge>& E){
    for(int i=0;i<n;i++)parent[i]=i;
    for(auto [u,v]:E)if(((S>>u)&1)&&((S>>v)&1))
        if(!join(u,v))return false;
    return true;
}
// For block copy c, local vertices 0..21,22..43 are the two disks.
// Local 44,45 are its two terminals in cyclic order.
int global_id(int c,int i){
    if(i<44) return 3+44*c+i;
    if(i==44) return c/2;
    if(i==45) return (c/2+1)%3;
    fail("local range");
}
int main(){
    ifstream in("G267.edges");
    int u,v,m=0; vector<Edge> entire;
    while(in>>u>>v){
        if(u<0||v>=N||u>=v||adj[u][v])fail("bad edge");
        adj[u][v]=adj[v][u]=true;entire.emplace_back(u,v);++m;
    }
    if(!in.eof()||m!=795)fail("bad edge file");
    vector<Edge> module,disk;
    for(int i=0;i<46;i++)for(int j=i+1;j<46;j++){
        bool a=adj[global_id(0,i)][global_id(0,j)];
        for(int c=1;c<6;c++)if(a!=adj[global_id(c,i)][global_id(c,j)])fail("unequal modules");
        if(a)module.emplace_back(i,j);
        if(j<22){
            if(a!=adj[global_id(0,i+22)][global_id(0,j+22)])fail("unequal disks");
            if(a)disk.emplace_back(i,j);
        }
    }
    cout<<"Six common modules with "<<module.size()<<" edges, two equal disks of "<<disk.size()<<" edges each\n";
    vector<Mask> good;
    size_t ct11=0,ct12=0;
    for(Mask S=0;S<(Mask(1)<<22);++S){
        int k=__builtin_popcountll(S);
        if(k==12){
            ct12++;
            if(forest(S,22,disk))fail("12-vertex forest in disk");
        }else if(k==11){
            ct11++;
            if(forest(S,22,disk))good.push_back(S);
        }
    }
    if(ct12!=646646||ct11!=705432||good.empty())fail("disk counts");
    cout<<"12-subsets "<<ct12<<", 0 forests. 11-subsets "<<ct11<<", "<<good.size()<<" forests\n";
    array<Mask,4> witness{};
    for(int state=0;state<4;++state){
        uint64_t count=0,bad=0;
        for(Mask A:good)for(Mask B:good){
            Mask S=A|(B<<22)|(Mask(state)<<44);
            if(!forest(S,46,module))continue;
            ++count;
            if(state==3 && root(44)!=root(45))++bad;
            // Prefer a witness omitting the three exterior sites. This only optimizes the lower bound.
            if(!(S&((Mask(1)<<1)|(Mask(1)<<24)|(Mask(1)<<25))))witness[state]=S;
        }
        cout<<"Terminal state "<<state<<" among "<<good.size()*good.size()<<" optimum pairs, compatible "<<count;
        if(state==3)cout<<", disconnected "<<bad;
        cout<<"\n";
        if(bad!=0)fail("both terminals could be disconnected");
    }
    // If k of the three poles are chosen, each chosen pair makes at least
    // one of the two associated disjoint blocks lose an internal vertex.
    int ub=0;
    for(int k=0;k<=3;++k)ub=max(ub,6*22+k-k*(k-1)/2);
    cout<<"Upper bound "<<ub<<"\n";
    if(2*ub>=N)fail("no strict upper bound");
    // Independent lower verification in the entire edge list.
    bool selected[N]{};
    selected[0]=true;
    for(int c=0;c<6;c++){
        int t=(c/2==0?1:(c/2==2?2:0));
        if(!witness[t])fail("need another lower witness");
        for(int i=0;i<44;i++)if((witness[t]>>i)&1)selected[global_id(c,i)]=true;
    }
    for(int i=0;i<N;i++)parent[i]=i;
    for(auto [a,b]:entire)if(selected[a]&&selected[b]&&!join(a,b))fail("cycle in lower witness");
    if(count(selected,selected+N,true)!=ub)fail("lower size mismatch");
    cout<<"Entire graph verified lower witness";
    for(int i=0;i<N;i++)if(selected[i])cout<<' '<<i;
    cout<<"\n";
}
