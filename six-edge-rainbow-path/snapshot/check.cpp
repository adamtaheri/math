// Local lemmas for the rainbow six-edge path. ISO C++17, no dependencies.
// Any incomplete branch, including exhaustion of storage, exits with failure.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Mask = uint64_t;
constexpr int N=40;
Mask bit(int x) { return Mask(1)<<x; }
int size_of(Mask t) { int r=0; for (;t;t&=t-1) ++r; return r; }
[[noreturn]] void fail(string s) { cerr<<"FAIL: "<<s<<endl; exit(1); }
struct Edge { int y,c; };
struct Graph {
    int n=0,k=0,m=0;
    array<vector<Edge>,N> adj;
    Mask nb[N]={}, palette[N]={};
    int degree(int x) const { return int(adj[x].size()); }
    bool proper(int x,int y,int c) const {
        return x!=y && !(nb[x]&bit(y)) && !((palette[x]|palette[y])&bit(c));
    }
    void add(int x,int y,int c) {
        if(max({x,y,c})>=N-1 || !proper(x,y,c)) fail("storage or properness");
        adj[x].push_back({y,c}); adj[y].push_back({x,c});
        nb[x]|=bit(y); nb[y]|=bit(x);
        palette[x]|=bit(c); palette[y]|=bit(c);
        n=max({n,x+1,y+1}); k=max(k,c+1); ++m;
    }
    // Can an arm from x grow by t edges, avoiding the two masks?
    bool arm(int x,int t,Mask vertices,Mask colors) const {
        if(!t) return true;
        for(auto [y,c]:adj[x])
            if(!(vertices&bit(y)) && !(colors&bit(c)) &&
               arm(y,t-1,vertices|bit(y),colors|bit(c))) return true;
        return false;
    }
    // Both endpoints and the new edge color are reserved. Grow the left arm,
    // then the right. If rooted, the end of the left arm has to be vertex 0.
    bool split(int left,int right,int t,Mask vertices,Mask colors,bool rooted) const {
        if((!rooted||left==0) && arm(right,t,vertices,colors)) return true;
        if(!t || (rooted && (vertices&1))) return false;
        for(auto [y,c]:adj[left])
            if(!(vertices&bit(y)) && !(colors&bit(c)) &&
               split(y,right,t-1,vertices|bit(y),colors|bit(c),rooted)) return true;
        return false;
    }
    bool legal(int x,int y,int c,int root_length) const {
        if(!proper(x,y,c)) return false;
        Mask v=bit(x)|bit(y), a=bit(c);
        if(split(x,y,5,v,a,false)) return false;
        if(root_length==6) return true;
        return !split(x,y,root_length-1,v,a,true) && !split(y,x,root_length-1,v,a,true);
    }
};
struct Proof {
    int root_length;
    int target[N]={};
    long long calls=0,by_degree=0,by_set=0;
    int max_n=0,max_k=0,max_m=0;
    explicit Proof(int r):root_length(r) { fill(target,target+N,4); target[0]=7; }
    // Only use a deletion if the displayed subset itself violates minimality.
    bool cheap(const Graph& g,const int cap[]) const {
        Mask pool=bit(g.n)-1;
        for(int x=0;x<g.n;x++) if(cap[x]-3>g.degree(x)) pool&=~bit(x);
        for(Mask s=pool;s;s=(s-1)&pool) {
            int gap=0;
            for(int x=0;x<g.n;x++) if(s&bit(x))
                gap+=2*(cap[x]-3)-size_of(g.nb[x]&s);
            if(gap<=0) return true;
        }
        return false;
    }
    // Focus adds a batch of edges at one vertex in increasing target order.
    // Graphs are copied, never mutated across sibling branches.
    void check(const Graph& g,int focus=-1,int lo=0) {
        ++calls; max_n=max(max_n,g.n); max_k=max(max_k,g.k); max_m=max(max_m,g.m);
        int cap[N]={}, best=-1, score=100000;
        vector<Edge> options;
        for(int x=0;x<g.n;x++) {
            if(focus>=0 && x!=focus) continue;
            int need=target[x]-g.degree(x);
            Mask ys=0,cs=0;
            vector<Edge> choices;
            // One new vertex (g.n) and one new color (g.k), independently.
            bool fresh=(focus<0 && x==0 && g.k<7);
            bool outside=(focus<0 && x==0 && !fresh && g.n<8);
            for(int y=0;y<=g.n;y++) for(int c=0;c<=g.k;c++) {
                if(!g.legal(x,y,c,root_length)) continue;
                ys|=bit(y);cs|=bit(c);
                if(y>=lo && (!fresh||c==g.k) && (!outside||y==g.n))
                    choices.push_back({y,c});
            }
            constexpr int infinity=1000;
            int extra=min((ys&bit(g.n))?infinity:size_of(ys),
                          (cs&bit(g.k))?infinity:size_of(cs));
            if(extra<need) { ++by_degree; return; }
            cap[x]=g.degree(x)+extra;
            if(need<=0) continue;
            int cost=10*int(choices.size())-11*(need-1);
            if(root_length==4 && x==0) cost+=5000;
            else if(fresh||outside) cost-=5000;
            if(cost<score) {score=cost;best=x;options=move(choices);}
        }
        if(focus<0 && cheap(g,cap)) {++by_set;return;}
        if(best<0) fail("unresolved graph");
        for(auto [y,c]:options) {
            Graph child=g;
            child.add(best,y,c);
            // Root additions chosen to introduce an unseen color or neighbor
            // do not participate in any sorted batch.
            if(child.degree(best)<target[best] && (best!=0 || focus>=0))
                check(child,best,y+1);
            else check(child);
        }
    }
    void run(const string& label,const Graph& seed,int focus=-1) {
        bool banned=seed.arm(0,root_length,1,0);
        for(int i=0;i<seed.n;i++) banned|=seed.arm(i,6,bit(i),0);
        if(!banned) check(seed,focus);
        cout<<label<<"  "<<calls<<"  "<<by_degree<<"  "<<by_set
            <<"  "<<max_n<<"  "<<max_k<<"  "<<max_m<<(banned?"  forbidden-seed":"")<<endl;
    }
};
Graph line(int length) {
    Graph g;
    for(int i=0;i<length;i++) g.add(i,i+1,i);
    return g;
}
int main() {
    cout<<"case  nodes  degree  deletion  max_vertices  max_colors  max_edges\n";
    for(int a=2;a<=5;a++) for(int b=a+1;b<=5;b++) {
        Graph g=line(5);g.add(0,a,5);g.add(0,b,6);
        Proof(6).run("A"+to_string(a)+to_string(b),g,0);
    }
    for(int a=0;a<=2;a++) for(int b=a+1;b<=2;b++) {
        Graph g=line(4);g.add(4,a,4);g.add(4,b,5);
        Proof p(5);p.target[4]=6;
        p.run("B"+to_string(a)+to_string(b),g,4);
    }
    for(int a=1;a<=4;a++) {
        Graph g=line(4);g.add(0,5,4);g.add(5,a,5);
        Proof p(5);p.target[5]=6;
        p.run("C"+to_string(a),g,5);
    }
    Graph g;
    g.add(0,1,0);for(int i=1;i<6;i++) g.add(1,i+1,i);
    Proof p(4);p.target[1]=6;p.run("D",g);
    cout<<"All local branches closed.\n";
}
