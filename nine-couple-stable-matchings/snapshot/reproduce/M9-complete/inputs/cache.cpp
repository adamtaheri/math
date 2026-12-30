// Support bounds for order 9 via the largest filter fitting in each subset.
// Compile g++ -O3 -std=c++20 layered.cpp -o layered
#include<bits/stdc++.h>
#include<x86intrin.h>
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <unordered_map>
#include <vector>
#include <string>
#include <numeric>
#include <map>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
#ifndef NPLAY
#define NPLAY 9
#endif
#ifndef CUT
#define CUT 4
#endif
constexpr int small=5, upper=1<<9;
int n,cap;

int pc(int a){return __builtin_popcount(a);}
int low(int a){return __builtin_ctz(a);}
using u16=uint16_t;using u64=uint64_t;
#include "next.h"
struct Edge{unsigned to;unsigned map;};
vector<const uint8_t*>codeptr;
struct Node{
 int first,cost;
 vector<int> part,mask,sizes;
 vector<unsigned char> C;
 int lim5=1;vector<int> limit;
 uint64_t fp;
 vector<Edge> arcs;
 vector<uint16_t> data;
 vector<u64> possible;
 int off4=0,off8=0;
};
deque<Node> nodes; unordered_map<string,unsigned> ids;
struct MC{unsigned id;vector<uint8_t> code;};
unordered_map<string,MC> codes;
long long arcs=0;
unsigned enter(const vector<int>&sizes,const vector<unsigned char>&c,int t,vector<int>&ord){
 int m=sizes.size(),z=1<<m;
 ord.resize(m);
 int push[upper]={},weights[9]={};
 iota(ord.begin(),ord.end(),0);
 for(int b=1;b<z;b++)if(c[b])for(int r=b;r;r&=r-1)weights[low(r)]+=c[b];
 stable_sort(ord.begin(),ord.end(),[&](int i,int j){
  if(sizes[i]!=sizes[j])return sizes[i]<sizes[j];
  if(c[1<<i]!=c[1<<j])return c[1<<i]<c[1<<j];
  return weights[i]<weights[j];
 });
 string key; key.reserve(z+10); key.push_back(m);
 for(int x:ord)key.push_back(sizes[x]+10);
 for(int b=1;b<z;b++){
  push[b]=push[b&(b-1)]|(1<<ord[low(b)]);
  key.push_back(c[push[b]]);
 }
 auto [it,created]=ids.emplace(key,nodes.size());
 if(created){
  auto &u=nodes.emplace_back();
  u.C.resize(z);u.sizes.resize(z);
  u.first=t;u.cost=0;
  for(int i:ord){
    u.part.push_back(sizes[i]);
    if(sizes[i]<0)u.cost-=sizes[i];
  }
  for(int b=0;b<z;b++){
   if(b)u.sizes[b]=u.sizes[b&(b-1)]+abs(u.part[low(b)]);
   u.C[b]=c[push[b]];
   if(u.sizes[b]<=n-2||b==z-1)u.mask.push_back(b);
  }
  assert(u.cost>0&&u.sizes[z-1]==n&&u.mask.size()<=255);

  if(n<=9){
    int d[256]={},p[9]={},st=0;for(int j=0;j<m;j++){p[j]=((1<<abs(u.part[j]))-1)<<st;st+=abs(u.part[j]);}
    vector<int>r;u.possible.assign(z,~0ull);
    for(int b=1;b<z;b++){
       d[b]=d[b&(b-1)]|p[low(b)];
       if(u.sizes[b]>5||u.C[b]==0)continue;
       int delta=u.C[b];for(int x:r)if(!((x>>6)&~b))delta-=x&63;
       assert(delta>=0&&delta<=20);
       if(delta)r.push_back(b*64+delta);
    }
    for(int b=0;b<z;b++){
       if(u.sizes[b]>5||!u.C[b])continue;
       Sig sig;int k=0;
       for(int x:r)if(!((x>>6)&~b)){
           assert(k<10);sig.s[k++]=_pext_u32(d[x>>6],d[b])*64+(x&63);
       }
       if(!profiles.count(sig)){u.first=9999;break;}u.possible[b]=extensions[sig];if(b==z-1)u.lim5=profiles.at(sig)&31;
    }
  }
 }else if(nodes[it->second].first!=9999)nodes[it->second].first=min(nodes[it->second].first,t);
 return it->second;
}
// A template uses one integer digit per source group in each block,
// indicating how many men it uses. Groups have signed sizes. Negative=marked.
struct Plan{
 int steps,changed;
 vector<int> next,old,carry,size;
 vector<pair<int,int>> small_rows;
 vector<pair<int,int>> tests;vector<pair<int,u64>> nextcheck;
};
map<vector<int>,vector<Plan>> plans;
const vector<Plan>& make(const vector<int>&part){
 auto [it,created]=plans.try_emplace(part);
 if(!created)return it->second;
 auto &out=it->second;
 int m=part.size();
 vector<int> rem(m);
 for(int j=0;j<m;++j)rem[j]=abs(part[j]);
 array<array<int,9>,5> blocks{};
 array<int,5> lengths{};
 auto emit=[&](int k){
  Plan f; f.steps=k;f.changed=0;
  int need[9]={};
  for(int h=0;h<k;h++){
    f.next.push_back(-lengths[h]);f.changed+=lengths[h];
    for(int i=0;i<m;++i)if(blocks[h][i])need[i]|=1<<h;
  }
  for(int i=0;i<m;++i)if(rem[i]){
    need[i]|=1<<(int)f.next.size(); f.next.push_back(rem[i]);
  }
  int count=1<<f.next.size();
  f.old.resize(count);f.carry.resize(count);f.size.resize(count);
  for(int d=1;d<count;++d){
   for(int j=0;j<m;++j)if((d&need[j])==need[j])f.old[d]|=1<<j;
   int ix=low(d);
   f.carry[d]=f.carry[d&(d-1)]+max(0,-f.next[ix]);
   f.size[d]=f.size[d&(d-1)]+abs(f.next[ix]);
   if(f.size[d]<=small)f.small_rows.emplace_back(d,f.old[d]);
  }
  // Convexity also applies before all other blocks are inserted.
  // For each initial group subset of total size at most four, precompute
  // a cost upper bound imposed by any selection of new blocks.
  for(int d=1;d<(1<<m);d++){
    int p=0;for(int a=d;a;a&=a-1)p+=abs(part[low(a)]);
    if(p>small)continue;
    int cap=p*(p-1);u64 check=0;
    for(int a=1;a<(1<<k);++a){
       int q=f.carry[a];if(q>small)continue;
       int u=p+q;
       for(int t=d;t;t&=t-1)for(int b=a;b;b&=b-1)
          u-=blocks[low(b)][low(t)];
       if(u>small)continue;
       // No three events on three people. At total cost 5 on three,
       // a swap adjacent to a triple would also repeat a pair.
       int lim=u*(u-1)-q;
       int shift=0,inside[4]={},outside[4]={},w=0,selected[2]={};
       for(int j=0;j<m;j++){
         int base=shift;
         for(int z=0;z<k;z++){
            int take=blocks[z][j];
            if(d>>j&1){inside[z]|=((1<<take)-1)<<base;base+=take;}
            else outside[z]+=take;
         }
         if(d>>j&1)shift+=abs(part[j]);
       }
       assert(shift==p);
       for(int z=0;z<k;z++)if(a>>z&1){
          assert(w<2);
          selected[w++]=inside[z]|(((1<<outside[z])-1)<<shift);shift+=outside[z];
       }
       int bit=bits5[selected[0]][selected[1]];assert(bit>0&&shift==u);
       check|=1ull<<bit;
       if(u==3&&q==2)lim=2;
       // q=3 on three allows two triples but no previous swap.
       cap=min(cap,lim);
    }
    if(cap<p*(p-1))f.tests.emplace_back(d,cap);
    if(check)f.nextcheck.emplace_back(d,check);
  }
  out.push_back(move(f));
 };
 auto rec=[&](auto self,int k,int i,int len,bool mark)->void{
    if(i==m){
      if(len<2||!mark||(k&&blocks[k]<blocks[k-1]))return;
      lengths[k]=len;emit(k+1);
      if(k+1<4)self(self,k+1,0,0,false);
      return;
    }
    int a=rem[i];
    for(int j=0;j<=a;++j){
      blocks[k][i]=j;rem[i]=a-j;
      self(self,k,i+1,len+j,mark||(j&&part[i]<0));
    }
    rem[i]=a;
 };
 rec(rec,0,0,0,false);
 return out;
}
void build(unsigned id){
 Node &u=nodes[id];int m=u.part.size();
 int idx[upper]={};for(int i=0;i<(int)u.mask.size();i++)idx[u.mask[i]]=i+1;
 auto &moves=make(u.part);
 for(auto& f:moves){
  if(u.first+f.changed>cap)continue;
  bool ok=true;
  for(auto [d,cost]:f.tests)if(u.C[d]>cost){ok=false;break;}
  if(!ok)continue;
  for(auto [d,required]:f.nextcheck)if(required&~u.possible[d]){ok=false;break;}
  if(!ok)continue;
  vector<unsigned char> c(f.old.size());
  for(auto [d,a]:f.small_rows){
    int s=f.size[d],q=f.carry[d],v=u.C[a]+q;
    if(v>s*(s-1)||(s==3&&(v==5||(v==6&&q==2)))){ok=false;break;}
    c[d]=v;
  }
  if(!ok)continue;
  vector<int>ord;
  unsigned to=enter(f.next,c,u.first+f.changed,ord);
  auto &v=nodes[to];if(v.first==9999)continue;
  // The matrix for the transition depends just on the two partitions
  // and which new groups receive the members of each old one.
  string op;op.reserve(32);
  for(int x:u.part)op.push_back(abs(x));
  op.push_back(0);
  for(int x:v.part)op.push_back(x+10);
  op.push_back(0);
  for(int j=0;j<m;++j){
    int a=0;
    for(int j2=0;j2<(int)ord.size();++j2)if(!(f.old[(c.size()-1)^(1<<ord[j2])]>>j&1))a|=1<<j2;
    assert(a>0&&a<256); op.push_back(a);
  }
  auto [entry,fresh]=codes.try_emplace(op);auto& code=entry->second.code;
  if(fresh){
    int mark=(1<<f.steps)-1;
    for(int d:v.mask){
      int b=0;for(int r=d;r;r&=r-1)b|=1<<ord[low(r)];
      assert(v.sizes[d]==f.size[b]);
      code.push_back(1<<pc(b&mark));
      int a=b&mark;
      for(int j=a;;j=(j-1)&a){
        int ix=idx[f.old[b^j]];
        assert(ix>0&&ix<256);code.push_back(ix);
        if(!j)break;
      }
    }
    entry->second.id=codeptr.size();codeptr.push_back(code.data());
  }
  u.arcs.push_back({to,entry->second.id});++arcs;
 }
}
// Summarize the values of C(S) for |S| through 4 under relabeling.
// Hash collisions can only increase a maximum. All masks here refer
// to physical participant labels local to one vertex.
uint64_t mix(uint64_t x) {
 x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
 x^=x>>27; x*=0x94d049bb133111ebULL;
 return x^(x>>31);
}
uint64_t signature(const Node &u,int b){
 int masks[9]={},d=0,r=0;
 for(int j=0;j<(int)u.part.size();j++){
   int k=abs(u.part[j]);
   masks[j]=((1<<k)-1)<<r;
   if((b>>j)&1)d|=masks[j];
   r+=k;
 }
 uint64_t h[9]={};
 for(int v=d;v;v=(v-1)&d){
   if(pc(v)>5)continue;
   int w=0;
   for(int t=b;t;t&=t-1)if(!(masks[low(t)]&~v))w|=t&-t;
   uint64_t code=mix(64*pc(v)+u.C[w]);
   for(int t=v;t;t&=t-1)h[low(t)]+=code;
 }
 sort(h,h+n);
 uint64_t ans=0;
 for(int i=n-pc(d);i<n;i++)ans=mix(ans+h[i]);
 return ans;
}
unordered_map<uint64_t,int> local[10];
int total[10]={1,1};
constexpr int STRIDE=88;
template<int W> struct V;
template<> struct V<2>{typedef u16 x __attribute__((vector_size(4)));};
template<> struct V<4>{typedef u16 x __attribute__((vector_size(8)));};
template<> struct V<8>{typedef u16 x __attribute__((vector_size(16)));};
template<int W> void bulk(Node&u,int start,int lo,int hi){
 using T=typename V<W>::x;
 const u16* source=u.data.data()+start;
 bool live=0;for(int a=0;a<W;++a)if(source[STRIDE+a])live=1;
 if(!live)return;
 for(int idx=lo;idx<hi;idx++){
   const auto& e=u.arcs[idx];auto &v=nodes[e.to];
   u16* dest=v.data.data()+start+v.cost;
   const auto* p=codeptr[e.map];
   for(int j=1;j<=(int)v.mask.size();j++){
     T val={},prior;
     int ways=*p++;
     while(ways--){T x;memcpy(&x,source+STRIDE*(*p++),sizeof(T));val+=x;}
     memcpy(&prior,dest+STRIDE*j,sizeof(T));
     prior=prior>val?prior:val;
     memcpy(dest+STRIDE*j,&prior,sizeof(T));
   }
 }
}
void calculate(int length){
 n=length;cap=n*(n-1);
 nodes.clear();ids.clear();codes.clear();arcs=0;plans.clear();codeptr.clear();
 fprintf(stderr,"size=%d\n",n);

 vector<int>ord;
 enter({-n},{0,0},0,ord);
 for(int k=0;k<=cap;k++){
  for(unsigned i=0;i<nodes.size();++i)if(nodes[i].first==k)build(i);
  if(!(k%4))fprintf(stderr,"k=%d nodes=%zu arcs=%lld tables=%zu time=%.2f\n",k,nodes.size(),arcs,codes.size(),clock()*1./CLOCKS_PER_SEC);
 }
 for(auto&u:nodes){
    if(u.first==9999)continue;
    u.data.resize((1+u.mask.size())*STRIDE);
    auto mid=partition(u.arcs.begin(),u.arcs.end(),[](Edge e){return nodes[e.to].cost<4;});
    auto top=partition(mid,u.arcs.end(),[](Edge e){return nodes[e.to].cost<8;});
    u.off4=mid-u.arcs.begin();u.off8=top-u.arcs.begin();
    u.fp=signature(u,u.mask.back());
    for(int b:u.mask){
      int size=u.sizes[b],lim=total[size];
      if(size>=2&&size<n){
         uint64_t k=signature(u,b);
         auto it=local[size].find(k);
         if(it!=local[size].end())lim=it->second;
         else lim=0;
      }
      u.limit.push_back(lim);
    }
 }

 nodes[0].data[STRIDE]=nodes[0].data[2*STRIDE]=1;
 int best=0;
 for(int t=0;t<=cap;t+=2){
  int hi[2]={};
  for(auto &u:nodes){
    if(u.first>t+1)continue;
    for(int s=t;s<=min(t+1,cap);s++){
       u16* a=u.data.data()+s;if(!a[STRIDE])continue;
       for(int j=0;j+1<(int)u.mask.size();++j)
         a[(j+1)*STRIDE]=min<int>(a[(j+1)*STRIDE],u.limit[j]);
       int total=a[u.mask.size()*STRIDE];assert(total<=16165);
       hi[s-t]=max(hi[s-t],total);
       if(n<=7){
         int &z=local[n][u.fp];
         z=max<int>(z,min<int>((n==7?85:n<=5?u.lim5:65535),total));
       }
    }
    if(t==cap)continue;
    bulk<2>(u,t,0,u.off4);
    if(t%4==2)bulk<4>(u,t-2,u.off4,u.off8);
    if(t%8==6)bulk<8>(u,t-6,u.off8,u.arcs.size());
  }
  for(int s=t;s<=min(t+1,cap);s++){
    best=max(best,hi[s-t]);
    printf("%d %d %d %.3f\n",n,s,hi[s-t],clock()*1./CLOCKS_PER_SEC);fflush(stdout);
  }
 }
 total[n]=best;
 fprintf(stderr,"max=%d signatures=%zu\n",best,local[n].size());
}
void write_cache(){
  ofstream out("cache.bin",ios::binary);
  auto put=[&](const auto&x){out.write((const char*)&x,sizeof(x));};
  auto vec=[&](const auto&v){put(unsigned(v.size()));out.write((const char*)v.data(),v.size()*sizeof(v[0]));};
  put(unsigned(nodes.size()));put(unsigned(codes.size()));
  for(auto&v:nodes){
    put(v.first);put(v.cost);
    vec(v.part);vec(v.mask);vec(v.sizes);vec(v.C);vec(v.limit);vec(v.arcs);vec(v.data);
    put(v.off4);put(v.off8);
  }
  for(auto& [k,v]:codes){
    put(v.id);vec(k);vec(v.code);
  }
  out.close();assert(out);
}
int main(){
 init5();
 for(int p=2;p<=7;p++)calculate(p);
 calculate(NPLAY);write_cache();
}
