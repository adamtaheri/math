// Exhaust all cuts of orders 0 through 4 by DFS after each prefix of size <=3.
// Every fourth deletion is checked using the DFS articulation criterion.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
static constexpr int n=267;
static vector<int> g[n];
static bool adj[n][n],removed[n],art[n];
static int label[n],low[n],tick;
static uint64_t counts[5]{};
[[noreturn]] static void fail(const char* msg){cerr<<msg<<"\n";exit(1);}
static void dfs(int u,int par){
    int kids=0;
    low[u]=label[u]=++tick;
    for(int v:g[u]) if(!removed[v] && v!=par){
        if(!label[v]){
            ++kids;dfs(v,u);
            low[u]=min(low[u],low[v]);
            if(par!=-1 && low[v]>=label[u])art[u]=true;
        }else low[u]=min(low[u],label[v]);
    }
    if(par==-1 && kids>=2)art[u]=true;
}
static void check(int k,int start){
    fill(label,label+n,0);fill(art,art+n,false);tick=0;
    int root=0;while(removed[root])++root;dfs(root,-1);
    if(tick!=n-k)fail("disconnected after <=3 deletions");
    ++counts[k];
    if(k==3){
        for(int d=start;d<n;d++){
            if(removed[d])fail("prefix invariant");
            if(art[d])fail("disconnected after four deletions");
            ++counts[4];
        }
        return;
    }
    for(int d=start;d<n;d++){
        removed[d]=true;check(k+1,d+1);removed[d]=false;
    }
}
int main(){
    ifstream in("G267.edges");
    int u,v,m=0;
    while(in>>u>>v){
        if(u<0||v>=n||u>=v||adj[u][v])fail("bad edge");
        adj[u][v]=adj[v][u]=true;
        g[u].push_back(v);g[v].push_back(u);++m;
    }
    if(!in.eof()||m!=795)fail("invalid edge file");
    check(0,0);
    uint64_t expected=1;
    for(int k=0;k<=4;++k){
        if(counts[k]!=expected)fail("count mismatch");
        cout<<k<<" deleted, "<<counts[k]<<" connected\n";
        expected=expected*(n-k)/(k+1);
    }
}
