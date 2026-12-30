#include <bits/stdc++.h>
using namespace std;
#ifndef ORDER
#define ORDER 9
#endif
constexpr int N=ORDER, X=(1<<N)-1,T=N*(N-1),K=4;
inline int pop(int i){return __builtin_popcount(i);}
inline int low(int i){return __builtin_ctz(i);}
using U=uint16_t;
struct Key{
 int marked; vector<int> g,r; // latest partition and rows mask*64+cost
 bool operator==(Key const& b) const{return marked==b.marked && g==b.g && r==b.r;}
};
struct Hash{
 size_t operator()(Key const& s) const{size_t x=s.marked+1;for(int g:s.g)x=x*10009+g;for(int r:s.r)x=x*20011+r;return x;}
};
struct Arc{int from,e,perm; vector<unsigned char> upd;};
struct Node{
 Key key;
 vector<int> dom;
 vector<Arc> in; vector<U> vals;
 int first;
 U *v(int t){return vals.data()+dom.size()*(t-first);}
};
deque<Node> graph;
unordered_map<Key,int,Hash> nodes;
vector<array<int,N>> perms;
map<array<int,N>,int> peri;
long long narcs;
int getid(Key&& key,int t){
 auto [it,ok]=nodes.emplace(key,graph.size());
 if(ok){
   auto& node=graph.emplace_back();node.first=t;
   node.key=move(key);
   auto& d=node.dom; d.push_back(0);
   for(int a:node.key.g){
      int lim=d.size();for(int j=0;j<lim;j++) if(pop(d[j]|a)<=N-2)d.push_back(d[j]|a);
   }
   d.push_back(X); assert(d.size()<256);
 }
 int id=it->second;
 graph[id].first=min(graph[id].first,t);
 return id;
}
void expand(int id,int t){
 auto& node=graph[id];auto& key=node.key;
 int norm[X+1]={},idx[X+1]={};
 for(int i=0;i<=X;++i)for(int g:key.g)if(!(g&~i))norm[i]|=g;
 for(int i=0;i<(int)node.dom.size();++i)idx[node.dom[i]]=i+1;

 int chosen[N];int cap[N][X+1]={};
 for(int r:key.r)cap[0][r>>6]=r&63;
 auto dfs=[&](auto& self,int m0,int e,int last)->void{

    for(int h=3;h<=X;h++){
       if(!(h&key.marked)||(e&h)||pop(h)<2||t+pop(e|h)>T)continue;
       int code=0;bool ok=true;
       for(int g:key.g){
          int v=h&g,a=g&~e;code=code*10+pop(v);
          if(v&&((v+(a&-a))&v)){ok=0;break;}
       }
       if(!ok||code<last)continue;
       int z=pop(h);
       auto cnew=cap[m0+1];memset(cnew,0,sizeof(cap[0]));
       if(z<=K)cnew[h]=z;
       for(int s=1;s<=X;s++)if(int c=cap[m0][s]){
          int u=s|h,p=pop(u);
          if(!(s&h))cnew[s]=c;
          if(p>K) continue;
          if(c+z>p*(p-1)||(p==3&&c+z==6&&z==2)){ok=0;break;}
          cnew[u]=max(cnew[u],c+z);
       }
       if(!ok)continue;
       chosen[m0]=h;self(self,m0+1,e|h,code);
    }
    if(!m0)return;
    for(int r:key.r){
       int s=r>>6,c=r&63,p=pop(s),a=0;
       for(int j=0;j<m0;j++)if(!(chosen[j]&~s))a+=pop(chosen[j]);
       if(c+a>p*(p-1)||(p==3&&a==2&&c==4))return;
    }

    vector<int> gs(chosen,chosen+m0);
    int* cs=cap[m0];
    for(int g:key.g) if(g&~e)gs.push_back(g&~e);
    int wt[N]={}; vector<int>rs;
    for(int s=1;s<=X;s++)if(cs[s]){
       rs.push_back(s);int f=cs[s]*(pop(s)==2?99991:pop(s)==3?947:1);
       for(int a=s;a;a&=a-1)wt[low(a)]+=f;
    }
    stable_sort(gs.begin(),gs.end(),[&](int a,int b){return tuple{int(!(a&e)),-wt[low(a)],-pop(a)} < tuple{int(!(b&e)),-wt[low(b)],-pop(b)};});
    Key k2;k2.marked=0;array<int,N> perm{};int inv[N]={};int m=0;
    for(int g:gs){
       int b=0;for(int a=g;a;a&=a-1){inv[low(a)]=1<<m;perm[m]=low(a);b|=1<<m;m++;}
       k2.g.push_back(b);if(g&e)k2.marked|=b;
    }
    for(int s:rs){int w=0;for(int a=s;a;a&=a-1)w+=inv[low(a)];k2.r.push_back(w*64+cs[s]);}
    sort(k2.r.begin(),k2.r.end());
    int to=getid(move(k2),t+pop(e));
    auto [it,ins]=peri.emplace(perm,perms.size());if(ins)perms.push_back(perm);
    auto& dest=graph[to];auto& arc=dest.in.emplace_back();narcs++;
    arc.from=id;arc.e=e;arc.perm=it->second;
    arc.upd.reserve(2*dest.dom.size());
    for(int d:dest.dom){
       int w=0;for(int a=d;a;a&=a-1)w+=1<<perm[low(a)];

       int sub=0,tot=0;
       for(int j=0;j<m0;j++)if((chosen[j]&w)==chosen[j])sub|=1<<j;
       arc.upd.push_back(1<<pop(sub));
       for(int a=sub;;a=(a-1)&sub){
          int use=w;
          for(int i=a;i;i&=i-1)use^=chosen[low(i)];
          int ix=idx[norm[use]];assert(ix);
          arc.upd.push_back(ix);if(!a)break;
       }
    }
 };
 dfs(dfs,0,0,0);
}
int bounds[T+1];
void build(){
 getid({X,{X},{}},0);
 for(int t=0;t<=T;t++){
   auto ne=graph.size();
   for(int i=0;i<ne;i++)if(graph[i].first==t)expand(i,t);
   if(t%4==0)cerr<<t<<" states "<<graph.size()<<" arcs "<<narcs<<" perms "<<perms.size()<<" time "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
 for(auto& node:graph){node.vals.assign((T+1-node.first)*node.dom.size()+1,0);}
 fill(graph[0].v(0)+1,graph[0].v(0)+1+graph[0].dom.size(),1);
 for(int t=0;t<=T;++t){
   int maxh=0,ct=0;
   for(auto& node:graph)if(node.first<=t){
      U* v=node.v(t);int l=node.dom.size();
      for(auto& a:node.in){
         auto& src=graph[a.from];int b=t-pop(a.e); if(b<src.first)continue;
         U* w=src.v(b);if(!w[1])continue;

         auto p=a.upd.data();
         for(int i=0;i<l;i++){
            int cnt=*p++,n=0;for(int j=0;j<cnt;j++)n+=w[*p++];
            assert(n<65535);v[i+1]=max<int>(v[i+1],n);
         }
      }
      for(int i=0;i+1<l;i++){
          constexpr int cap[]={1,1,2,3,10,25,60,125,268,2000};
          v[i+1]=min<int>(cap[pop(node.dom[i])],v[i+1]);
      }
      maxh=max<int>(maxh,v[l]);if(v[l]>=421)ct++;
   }
   bounds[t]=maxh;
   cout<<t<<" "<<maxh<<" "<<ct<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
}
int main(){build();return 0;}
