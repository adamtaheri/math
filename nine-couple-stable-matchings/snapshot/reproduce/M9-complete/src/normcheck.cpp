// Standalone empirical differential test for rn.hpp (which includes norm.hpp)
// and fast.hpp. Build with assertions enabled. No external input or I/O files.
// g++ -O2 -std=c++17 normcheck.cpp -o /tmp/normcheck && nice -n 15 /tmp/normcheck
// This tests local kernels and their preconditions, not coverage of any profile
// search, global state generator, or the correctness of any external caller.
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <map>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <sys/resource.h>
using namespace std;
using B=unsigned char;
using LL=long long;
int low(unsigned i){return __builtin_ctz(i);}
int pc(unsigned i){return __builtin_popcount(i);}
struct Key {string key;};
struct Edge {int to,d;};
struct State {int g;vector<Edge> edges;};
vector<Key> ops;
vector<State> Gs; // no graph needed to test wire()
#include "rn.hpp"
#include "fast.hpp"
#ifdef NDEBUG
#error Please enable assertions
#endif

namespace independent {
using Word=vector<int>;
using Perm=array<B,9>;
struct Hash {
 size_t operator()(Mat x) const {
   return size_t(x)^(size_t(x>>64)*0xf39cc0605cedc835ULL);
 }
};
Mat transpose(Mat b){
 Mat r=0;
 for(int i=0;i<9;i++)for(int j=0;j<9;j++)
   if((b>>(i*9+j))&1)r|=Mat(1)<<(9*j+i);
 return r;
}
// Left, right and met[] all use original token labels. No normalization,
// quotient by side exchange, or omission of currently matched pairs in met[].
struct Tokens {
 Perm left,right;
 array<unsigned short,9> met;
 Tokens(){
   for(int i=0;i<9;i++){left[i]=right[i]=i;met[i]=1<<i;}
 }
 // Exact comparison key only. A key determines all future legality tests
 // up to independent relabelling of the two sets of tokens. Do not fold
 // under side exchange, even if two keys are transposes.
 Mat key()const{
   Mat r=0;
   for(int i=0;i<9;i++){
     unsigned h=met[left[i]];
     assert(h&(1u<<right[i]));
     for(int j=0;j<9;j++)if(j!=i&&(h&(1u<<right[j])))r|=Mat(1)<<(9*i+j);
   }
   return r;
 }
};
using Ref=unordered_map<Mat,Tokens,Hash>;
Ref start() {return {{0,Tokens{}}};}

vector<Perm> assignments[8],cycles[8];
void init(){
 for(int k=2;k<=7;k++){
   Perm a{};iota(a.begin(),a.end(),0);
   do{
     assignments[k].push_back(a);
     int p=0,length=0;
     do{p=a[p];length++;}while(p);
     if(length==k)cycles[k].push_back(a);
   }while(next_permutation(a.begin(),a.begin()+k));
   assert(assignments[k].size()==k*cycles[k].size());
 }
}
struct Stats{
 LL comparisons=0,oriented=0,supplied=0,dead=0,placements=0,forbidden=0;
 LL fast[5]={},tested[8]={};
 LL biggest=0,dups=0;
} st;
Ref labelledStep(const Ref& in,const Word& gate){
 Ref out;
 const int k=gate.size();
 assert(k>=2&&k<=7&&set<int>(gate.begin(),gate.end()).size()==gate.size());
 ++st.tested[k];
 for(auto&kv:in){
   const Tokens& t=kv.second;
   for(const Perm& c:cycles[k]){
     Tokens z=t; bool ok=true;
     for(int j=0;j<k;j++){
       int m=t.left[gate[j]],w=t.right[gate[c[j]]];
       if(t.met[m]&(1<<w)){ok=false;break;}
       z.met[m]|=1<<w;
     }
     if(!ok){++st.forbidden;continue;}
     // p sends an INPUT index to an OUTPUT index. All k! included here,
     // regardless of prior use, symmetry, or which side moved last.
     for(const Perm& p:assignments[k]){
       for(int j=0;j<k;j++){
         z.left[gate[p[j]]]=t.left[gate[j]];
         z.right[gate[p[j]]]=t.right[gate[c[j]]];
       }
       out.emplace(z.key(),z);
       ++st.placements;
     }
   }
 }
 return out;
}
bool matches(const vector<Pair>& kernel,const Ref& ref,bool count=false){
 unordered_set<Mat,Hash> observed;
 for(auto a:kernel){
   if(a.b>a.r||a.r!=transpose(a.b)||!ref.count(a.b)||!ref.count(a.r))return false;
   if(!observed.insert(a.b).second&&count)++st.dups;
   observed.insert(a.r);
 }
 if(observed.size()!=ref.size())return false;
 if(count){
   ++st.comparisons;
   st.oriented+=ref.size();st.supplied+=kernel.size();
   st.biggest=max(st.biggest,LL(ref.size()));
   if(ref.empty())++st.dead;
 }
 return true;
}
void verify(const Ref& r,bool accepted){
 if(accepted!=!r.empty()||!matches(ways[msteps],r,true)){
   cerr<<"mismatch at "<<msteps<<" gates, kernel "<<ways[msteps].size()<<", reference "<<r.size()<<"\n";
   for(int i=0;i<msteps;i++){
     for(int j=0;j<steps[i].k;j++)cerr<<steps[i].port[j];
     cerr<<' ';
   }
   cerr<<'\n';abort();
 }
}
void add(const Word& w){
 assert(msteps<36);
 Step&s=steps[msteps++];s.k=w.size();copy(w.begin(),w.end(),s.port);
}
Ref gate(const Ref& in,const Word& w){
 int i=msteps;add(w);auto r=labelledStep(in,w);verify(r,extend(i,0));
 return r;
}
void controls(){
 seed();msteps=0;verify(start(),true);
 auto x=gate(start(),{0,1}); assert(x.size()==1);
 auto y=gate(x,{0,1}); assert(y.empty());
 // Reuse depth 1 after a rejected branch.
 msteps=0;
 auto z=gate(start(),{7,1,8,0});
 assert(z.size()==6&&ways[1].size()==3);
 auto bad=ways[1];
 bad.pop_back();assert(!matches(bad,z)); // omitted output state
 bad=ways[1];
 bad[0].r=bad[0].b;assert(!matches(bad,z)); // forged transpose
 bad=ways[1];bad.push_back({0,0});assert(!matches(bad,z)); // spurious history
 // force the production table epoch rollover in both implementations.
 tick=UINT_MAX;
 auto a=gate(z,{1,6});
 assert(tick==1&&!a.empty());
 tick=UINT_MAX;add({7,8});add({5,6});
 auto b=labelledStep(labelledStep(a,{7,8}),{5,6});
 bool ok=fastLayer(2,0);assert(tick==1);verify(b,ok);
 cout<<"controls: legal first swap, blocked repeat, six oriented 4-cycle states, "
       "missing/forged/spurious states rejected, both epoch rollovers passed\n";
}
// All gate subsets (canonical order) through depth d, including failed prefixes.
// A failed prefix represents every extension, since emptiness is absorbing.
void exhaustive(int n,int maxK,int depth){
 vector<Word> alphabet;
 for(int s=0;s<(1<<n);s++)if(pc(s)>=2&&pc(s)<=maxK){
   Word w;
   for(int j=0;j<n;j++)if(s>>j&1)w.push_back(j);
   alphabet.push_back(w);
 }
 msteps=0;
 LL covered=0,blocked=0;
 auto search=[&](auto self,const Ref& a,int d)->void{
   if(!d||a.empty()){
     LL copies=1;for(int j=0;j<d;j++)copies*=alphabet.size();
     covered+=copies;if(a.empty())blocked+=copies;
     return;
   }
   for(auto&w:alphabet){
     auto b=gate(a,w);self(self,b,d-1);--msteps;
   }
 };
 search(search,start(),depth);
 cout<<"exhaustive subsets n="<<n<<" k=2.."<<maxK<<" depth="<<depth<<" words="<<covered
     <<" infeasible="<<blocked<<"\n";
}
// Every unordered matching of a subset of the nine ports, in canonical order,
// against several histories, followed by independent sequential and fused checks.
void disjoint(const vector<Word>& prefix){
 msteps=0;auto initial=start();
 for(auto&w:prefix)initial=gate(initial,w);
 assert(!initial.empty());
 const int before=msteps;
 vector<Word> list;
 LL tested=0,blocked=0;
 auto generate=[&](auto self,int unused)->void{
   if(!unused){
     Ref r=initial;msteps=before;
     for(auto&w:list){add(w);r=labelledStep(r,w);}
     bool seq=extend(before,0);
     // extend exits early on dead prefixes; later buffers can be stale.
     assert(seq==!r.empty());
     if(seq)verify(r,seq);
     bool fused=fastLayer(before,0);
     assert(fused==!r.empty());
     if(fused||(!prefix.empty()&&list.size()>=2))verify(r,fused);
     if(!prefix.empty()&&list.size()>=2)++st.fast[list.size()];
     ++tested;blocked+=r.empty();
     return;
   }
   int i=low(unused);
   unused^=1<<i;
   self(self,unused);
   for(int rem=unused;rem;rem&=rem-1){
     int j=low(rem);
     list.push_back({j,i});self(self,unused^(1<<j));list.pop_back();
   }
 };
 generate(generate,511);assert(tested==2620);
 cout<<"all disjoint swap layers after "<<before<<" gates: "<<tested<<" infeasible="<<blocked<<"\n";
}
mt19937_64 rng(0xd6715eadb9138009ULL);
int uniform(int n){return rng()%n;}
Perm scramble(){
 Perm p{};iota(p.begin(),p.end(),0);
 for(int j=8;j>0;j--)swap(p[j],p[uniform(j+1)]);
 return p;
}
void randomTests(){
 LL total=0,blocked=0,finished=0,cap=0;
 int longest=0;
 for(int rep=0;rep<5000;rep++){
   msteps=0;auto r=start();
   int len=rep%2?36:5+uniform(15);
   while(msteps<len&&!r.empty()){
     auto p=scramble();int pick=uniform(100);
     int k=rep%2?2:(pick<69?2:pick<96?3:pick<99?4:5);
     if(assignments[k].size()*cycles[k].size()*r.size()>12000)k=2;
     if(r.size()>4500){cap++;break;}
     int size=min(len-msteps,1+uniform(4));
     if(k!=2||rep%3==0)size=1;
     if(size==1){
       Word w(p.begin(),p.begin()+k);
       r=gate(r,w);
     }else{
       int before=msteps;
       for(int j=0;j<size;j++){
         Word w{p[2*j],p[2*j+1]};add(w);r=labelledStep(r,w);
       }
       bool ok=fastLayer(before,0);
       assert(ok==!r.empty());
       if(ok||before)verify(r,ok);
       if(before)++st.fast[size];
     }
   }
   ++total;blocked+=r.empty();finished+=!r.empty()&&msteps==len;
   longest=max(longest,msteps);
   if(st.placements>8200000)break;
 }
 cout<<"random networks "<<total<<" blocked="<<blocked<<" live at requested depth="<<finished
     <<" stopped at explicit state cap="<<cap<<" longest prefix="<<longest<<"\n";
}
int visited(const Tokens& t){
 int n=0;for(unsigned row:t.met)n+=__builtin_popcount(row);return n;
}
void grid(){
 msteps=0;auto a=start();
 for(int block=0;block<3;block++){
   if(block==2){
     // The prefix can visit two 3x3 blocks for each group of men.
     // This alternative tail adds 26 of the remaining 27 pairs.
     const vector<Word> tail={{0,4,6},{2,3,8},{1,5,7,6},{3,5,4},
                               {7,8},{6,7},{3,5,4},{0,1,2},{0,1,2}};
     const int previous=msteps;
     auto z=a;
     for(const auto& w:tail){z=gate(z,w);assert(!z.empty());}
     for(auto& kv:z)assert(visited(kv.second)==80);
     assert(msteps==24);
     cout<<"24-gate mixed path: "<<z.size()<<" oriented 80-cell terminal states\n";
     assert(gate(z,{0,8}).empty());
     msteps=previous;
   }
   if(block)for(int col=0;col<3;col++){
     a=gate(a,{col,col+3,col+6});assert(!a.empty());
   }
   for(int row=0;row<9;row+=3)for(int rep=0;rep<2;rep++){
     a=gate(a,{row,row+1,row+2});assert(!a.empty());
   }
 }
 assert(a.size()==1&&msteps==24&&visited(a.begin()->second)==81);
 assert(gate(a,{2,7}).empty());
 cout<<"grid of 24 triple gates: single 81-cell terminal state\n";
}
void bigCycles(){
 for(int k=5;k<=7;k++){
   msteps=0;
   auto p=scramble();
   auto a=gate(start(),Word(p.begin(),p.begin()+k));
   assert(a.size()==cycles[k].size());
   auto b=gate(a,{p[0],p[1]});
   cout<<"fresh "<<k<<"-cycle oriented states="<<a.size()<<", after internal swap="<<b.size()<<"\n";
 }
 msteps=0;
 auto a=gate(start(),{2,1});
 auto b=gate(a,{5,8,6,3,1,0});
 cout<<"mixed fresh/used 6-cycle oriented states="<<b.size()<<"\n";
}
// For fixed source and target sizes, exhaust all 9! labelled wire maps.
// Record the ordered source IDs in each target (sorted within each target)
// for each possible binary incidence key. This records multiplicities exactly.
void wiring(const Word& src,const Word& dst,int marked){
 int m=src.size(),n=dst.size();assert(marked>=1&&marked<=n);
 string head;
 Perm owner{};int x=0;
 for(int i=0;i<m;i++){head+=char(src[i]);for(int j=0;j<src[i];j++)owner[x++]=i;}
 assert(x==9);head+=char(0);
 for(int j=0;j<n;j++)head+=char(j<marked?10-dst[j]:10+dst[j]);
 head+=char(0);
 map<string,set<Perm>> expected;
 Perm p{};iota(p.begin(),p.end(),0);
 unsigned checked=0;
 do{
   int a=0;
   Perm repr{};
   string key=head+string(m,char(0));
   for(int j=0;j<n;j++){
     int l=a;
     for(int h=0;h<dst[j];h++){
       B i=owner[p[a]];repr[a++]=i;
       key[head.size()+i]|=char(1<<j);
     }
     sort(repr.begin()+l,repr.begin()+a);
   }
   assert(a==9);
   expected[key].insert(repr);++checked;
 }while(next_permutation(p.begin(),p.end()));
 assert(checked==362880);
 ops.clear();wire.clear();
 for(auto& kv:expected)ops.push_back({kv.first});
 precalc();
 int count=0;
 for(size_t k=0;k<ops.size();k++){
   const auto&want=expected.at(ops[k].key);
   set<Perm>got;
   for(auto&a:wire[k]){
     Perm code{};unsigned seen=0;
     for(int i=0;i<9;i++){
       assert(a.seq[i]<9);seen|=1<<a.seq[i];code[i]=owner[a.seq[i]];
     }
     assert(seen==511&&a.n==marked);
     assert(got.insert(code).second);
     auto test=scramble();
     Ports old{};copy(test.begin(),test.end(),old.p);
     msteps=0;auto result=applyWire(a,old);assert(msteps==marked);
     int u=0;
     for(int j=0;j<n;j++){
       if(j<marked)assert(steps[j].k==dst[j]);
       for(int h=0;h<dst[j];h++){
         assert(result.p[u]==test[a.seq[u]]);
         if(j<marked)assert(steps[j].port[h]==result.p[u]);
         ++u;
       }
     }
     ++count;
   }
   assert(got==want);
 }
 cout<<"wiring "<<m<<"x"<<n<<" placements="<<checked<<" keys="<<ops.size()
     <<" multiplicity arrays="<<count<<" marked="<<marked<<"\n";
}
void run(){
 init();controls();grid();
 exhaustive(9,2,3);
 exhaustive(5,3,3);
 exhaustive(4,4,3);
 disjoint({});disjoint({{0,1},{1,2}});
 disjoint({{7,4,1},{0,4},{5,8,2}});
 randomTests();bigCycles();
 wiring({4,5},{4,5},2);wiring({3,3,3},{3,2,2,2},4);
 wiring({2,2,2,2,1},{5,3,1},2);wiring({6,3},{2,1,1,1,1,1,1,1},1);
 wiring({2,1,1,1,1,1,1,1},{3,6},1);
 cout<<"compared="<<st.comparisons<<" dead="<<st.dead<<" reference oriented states="<<st.oriented
     <<" kernel entries="<<st.supplied<<" (duplicates="<<st.dups<<") largest oriented set="<<st.biggest<<"\n";
 cout<<"reference labelled output placements="<<st.placements<<" rejected cycles="<<st.forbidden<<"\n";
 for(int i=2;i<=7;i++)cout<<"gate size "<<i<<" reference calls="<<st.tested[i]<<"\n";
 for(int i=2;i<=4;i++)cout<<"fused layers of "<<i<<" swaps="<<st.fast[i]<<"\n";
 cout<<"PASS exact local agreement on stated tests only. No claim of global coverage.\n";
}
}
int main(){
 cout<<unitbuf;
 independent::run();
 rusage ru{};getrusage(RUSAGE_SELF,&ru);
 cout<<"cpu_seconds="<<double(clock())/CLOCKS_PER_SEC<<" peak_RSS_KiB="<<ru.ru_maxrss<<"\n";
}
