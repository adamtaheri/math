#include<bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using U=uint16_t;
using B=uint8_t;
constexpr int STRIDE=88;
inline int pc(int x){return __builtin_popcount(x);}
inline int low(int x){return __builtin_ctz(x);}
inline double cpu(){return clock()/1e6;}
struct Edge{unsigned to,map;};
struct Node{
 int first,cost;
 vector<int> part,mask,sizes;
 vector<B> C;
 vector<int> limit;
 vector<Edge> arcs;
 vector<U> data;
 int off4,off8;
 int z(){return mask.size();}
 U* full(){return data.data()+STRIDE*z();}
};
struct Map{string key;vector<B> input;int last;};
vector<Node>nodes;
vector<Map>ops;
using G=array<U,STRIDE>;
vector<G> gain;
void load(){
 ifstream f("cache.bin",ios::binary);
 auto read=[&](auto &x){assert(f.read((char*)&x,sizeof(x)));};
 auto vec=[&](auto &v){unsigned n;read(n);v.resize(n);if(n)assert(f.read((char*)v.data(),n*sizeof(v[0])));};
 unsigned n,k;read(n);read(k);nodes.resize(n);ops.resize(k);gain.resize(n);
 for(auto&u:nodes){
   read(u.first);read(u.cost);
   vec(u.part);vec(u.mask);vec(u.sizes);vec(u.C);vec(u.limit);vec(u.arcs);vec(u.data);
   read(u.off4);read(u.off8);
 }
 for(unsigned j=0;j<k;j++){
    unsigned i;read(i);auto&m=ops[i];
    vec(m.key);vec(m.input);
    for(int h=0;h<(int)m.input.size();h+=m.input[h]+1)m.last=h;
 }
 assert(f.peek()==EOF);
 fprintf(stderr,"load %u %u %.3f\n",n,k,cpu());
}
inline int score(int i,int t,Edge e){
 auto&q=nodes[e.to];auto&o=ops[e.map];auto*p=o.input.data()+o.last;
 int val=gain[e.to][t+q.cost];
 auto d=nodes[i].data.data()+t;
 for(int j=1;j<=*p;j++)val+=d[STRIDE*p[j]];
 return val;
}
