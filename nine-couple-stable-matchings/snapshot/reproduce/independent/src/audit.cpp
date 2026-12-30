// Self-contained verifier for an order-nine cache and continuation bounds.
// No source from the tested programs is included. Use identical ABI for data.
#include <bits/stdc++.h>
using namespace std;
#ifdef NDEBUG
#error run with assertions
#endif
using byte9=uint8_t;
using word=uint16_t;
using Nat=uint64_t;
using Wires=array<byte9,9>;
static constexpr int stride=88, lastCost=72;
struct Link {unsigned target,operation;};
struct State {
 int first,cost;
 vector<int> groups, masks;
 vector<Link> next;
 vector<word> values;
 array<word,stride> allowance;
 array<int,73> eligible{};
 word H(int q,int t) const {return values.at((q+1)*stride+t);}
 word peak(int t) const {return H(masks.size()-1,t);}
};
struct Operation {
 vector<int> from, into, recipients;
 vector<vector<int>> projections;
 vector<Wires> assignments;
 vector<pair<int,int>> exchanges;
};
struct Arc {int past; unsigned op; int ceiling;};
struct Vertex {int id,t; vector<Arc> prev;};
vector<State> states;
vector<Operation> maps;
vector<Vertex> vertices;
int threshold;
int cardinal(int x){return __builtin_popcount(x);}
template<class T> void fetch(ifstream&in,T&data){
 static_assert(is_trivially_copyable_v<T>);
 in.read((char*)&data,sizeof(data));assert(in);
}
template<class T> void fetchList(ifstream&in,vector<T>&data){
 static_assert(is_trivially_copyable_v<T>);
 unsigned sz;fetch(in,sz); data.resize(sz);
 if(sz)in.read((char*)data.data(),sz*sizeof(T));
 assert(in);
}
vector<int> domains(const vector<int>&sizes){
 vector<int> masks;
 for(int i=0;i<(1<<sizes.size());i++){
  int n=0;
  for(int j=0;j<(int)sizes.size();j++)if(i&(1<<j))n+=abs(sizes[j]);
  if(n!=8)masks.push_back(i);
 }
 return masks;
}
void decode(Operation&op,vector<byte9> key,vector<byte9> stream){
 int i=0;
 while(key.at(i)!=0)op.from.push_back(key[i++]);
 ++i;
 while(key.at(i)!=0)op.into.push_back(key[i++]-10);
 ++i;
 while(i<int(key.size()))op.recipients.push_back(key[i++]);
 assert(op.recipients.size()==op.from.size());
 auto dom=domains(op.from);
 auto codom=domains(op.into);
 int mark=0,pos=0;
 for(int j=0;j<(int)op.into.size();j++){
  if(op.into[j]<0){mark|=1<<j;op.exchanges.emplace_back(pos,-op.into[j]);}
  else{
   int sources=0;
   for(int v:op.recipients)sources+=(v>>j)&1;
   assert(sources==1);
  }
  pos+=abs(op.into[j]);
 }
 assert(pos==9 && accumulate(op.from.begin(),op.from.end(),0)==9);
 size_t ix=0;
 for(int m:codom){
   vector<int> row;
   for(int x=0;x<=m;x++)if(!(x&~(m&mark))){
     int old=0;
     for(int j=0;j<(int)op.from.size();j++)
      if(((m^x)&op.recipients[j])==op.recipients[j])old|=1<<j;
     int q=find(dom.begin(),dom.end(),old)-dom.begin();
     assert(q<int(dom.size()));row.push_back(q);
   }
   sort(row.begin(),row.end());
   vector<int> supplied;int length=stream.at(ix++);
   for(int j=0;j<length;j++)supplied.push_back(int(stream.at(ix++))-1);
   sort(supplied.begin(),supplied.end());
   assert(row==supplied);
   op.projections.push_back(row);
 }
 assert(ix==stream.size());
 auto &row=op.projections.back();assert(row.back()==int(dom.size())-1);
 assert(count(row.begin(),row.end(),row.back())==1);
}
void read_cache(string dir) {
 ifstream in(dir+"/cache.bin",ios::binary), cert(dir+"/cost.bin",ios::binary);assert(in&&cert);
 unsigned n,k;fetch(in,n);fetch(in,k);
 assert(n==87455&&k==66833);
 states.resize(n);maps.resize(k);
 for(auto&x:states){
   fetch(in,x.first);fetch(in,x.cost);
   fetchList(in,x.groups);fetchList(in,x.masks);
   vector<int> a,b;vector<byte9> c;
   fetchList(in,a);fetchList(in,c);fetchList(in,b);
   fetchList(in,x.next);fetchList(in,x.values);
   int off4,off8;fetch(in,off4);fetch(in,off8);
   fetch(cert,x.allowance);
   if(x.first>lastCost){assert(x.values.empty()&&x.next.empty());continue;}
   assert(x.masks==domains(x.groups));
   assert(x.values.size()==(x.masks.size()+1)*stride);
   int cost=0;
   for(int s:x.groups)cost+=max(0,-s);
   assert(cost==x.cost);
 }
 assert(cert.peek()==EOF);
 for(unsigned i=0;i<k;i++){
   unsigned id;fetch(in,id);assert(id<k&&maps[id].from.empty());
   vector<byte9> key, rows;fetchList(in,key);fetchList(in,rows);decode(maps[id],key,rows);
 }
 assert(in.peek()==EOF);
 cout<<"All "<<k<<" operation matrices matched independent subset projections.\n"<<flush;
}
void verify_cache(){
 Nat active=0, tested=0, edges=0, critical=0;
 for(int i=0;i<(int)states.size();i++){
   auto &s=states[i];if(s.first>72)continue;
   for(int t=0;t<=72;t++){
     int h=s.peak(t);
     assert(h<=508);
     assert(s.H(0,t)==bool(h));
     assert(!h||s.first<=t);
     for(int q=0;q+1<(int)s.masks.size();q++){
       int v=s.H(q,t);assert(v<=85&&(h||!v));
     }
     if(!h)continue;
     ++active;
     if(t>70 || h+s.allowance[t]<threshold)continue;
     s.eligible[t]=vertices.size()+1;
     vertices.push_back({i,t,{}});
   }
 }
 assert(states[0].first==0&&states[0].H(0,0)==1&&states[0].H(1,0)==1);
 assert(states[0].groups==vector<int>{-9});
 for(int i=0;i<int(states.size());i++){
   auto &s=states[i];
   vector<int> absgrp=s.groups;for(auto&k:absgrp)k=abs(k);
   for(auto e:s.next){
     ++edges;
     auto &o=maps.at(e.operation);auto &d=states.at(e.target);
     assert(absgrp==o.from && d.groups==o.into);
     assert(d.first<=72&&d.cost>=2&&d.cost<=9);
     int last=72-d.cost;
     auto &r=o.projections.back();
     array<unsigned,73> extra{};
     for(int k=0;k<int(r.size())-1;k++){
       auto v=&s.values[(r[k]+1)*stride];
       for(int t=0;t<=last;t++)extra[t]+=v[t];
     }
     auto *a=s.values.data()+s.masks.size()*stride;
     auto *b=d.values.data()+d.masks.size()*stride+d.cost;
     for(int t=s.first;t<=last;t++){
       if(!a[t])continue;
       ++tested;
       int h=a[t]+extra[t], gain=extra[t]+d.allowance[t+d.cost];
       assert(h<=b[t]);assert(gain<=s.allowance[t]);
       if(t+d.cost<=70 && a[t]+gain>=threshold){
          ++critical;
          int j=d.eligible[t+d.cost]-1,prev=s.eligible[t]-1;
          assert(j>=0 && prev>=0);
          vertices.at(j).prev.push_back({prev,e.operation,a[t]+gain});
       }
     }
   }
 }
 assert(edges==58694139);
 cout<<"Read "<<edges<<" arcs with "<<active<<" live state/cost pairs. Verified "<<tested
     <<" scalar forward-full and reverse inequalities.\n";
 cout<<"Threshold "<<threshold<<", "<<vertices.size()<<" vertices and "<<critical<<" arcs.\n"<<flush;
}
// Additional checks for the exact-70 run. No production source included.
// Vertex numbering here is state-major. Match certificate by (state,cost).
using Grid=vector<word>;
struct Witness {
 int j=-1,g=-1;
 vector<Grid> box;
 vector<pair<int,unsigned>> incoming;
 Grid upper;
};
void verify_front(const string &roster){
 const int nv=vertices.size();
 vector<Witness> cert(nv);
 vector<int> headroom(nv,-1);
 vector<vector<int>> order(71);
 long live=0,arcs=0,loaded=0,columns=0,nbox=0,tried=0,needed=0,passed=0,nword=0;
 for(int p=0;p<nv;p++)order[vertices[p].t].push_back(p);
 for(int t=70;t>=0;t--)for(int p:order[t]){
   auto &v=vertices[p];auto &s=states[v.id];
   if(t==70 && s.peak(70)>=threshold){headroom[p]=0;}
   if(headroom[p]<0)continue;
   live++;
   for(auto e:v.prev){
     auto &q=vertices.at(e.past);auto &a=states[q.id];
     int g=e.ceiling-s.allowance[t]-a.peak(q.t)+headroom[p];
     if(a.peak(q.t)+g>=threshold){
       arcs++;headroom[e.past]=max(headroom[e.past],g);
     }
   }
 }
 cout<<"Exact end budget "<<live<<" vertices, "<<arcs<<" edges, "<<count_if(order[70].begin(),order[70].end(),[&](int p){return headroom[p]>=0;})<<" possible endings.\n"<<flush;
 ifstream f("front.bin",ios::binary);
 auto num=[&](){int x;fetch(f,x);return x;};
 ifstream r(roster);assert(r);
 int terminal=0;
 for(int j=num();j!=-1;j=num()){
    auto id=num(),t=num(),g=num();
    auto &s=states.at(id);
    int p=s.eligible.at(t)-1;
    auto &c=cert.at(p);assert(c.j<0&&g==headroom[p]&&g>=0);
    c.j=j;c.g=g;loaded++;
    int nf=num();assert(nf>0);nbox+=nf;
    int m=s.masks.size();c.box.resize(nf,Grid(m));
    int maximum=0;
    for(auto&b:c.box){
       f.read((char*)b.data(),2*m);assert(f);
       for(int d=0;d<m;d++)assert(b[d]<=s.H(d,t));
       maximum=max(maximum,int(b.back()));
    }
    int n=num();assert(n>=0);columns+=n;
    for(int a=0;a<n;a++){
       int u=num();int op=num();
       c.incoming.push_back({u,op});assert(u<j);
    }
    c.upper.resize((m+1)*n);nword+=c.upper.size();
    if(n)f.read((char*)c.upper.data(),2*c.upper.size());
    assert(f);
    if(t==70){
       int ordinal,index,sid,baseline,end;
       assert(r>>ordinal>>index>>sid>>baseline>>end);
       assert(ordinal==terminal++ && index==j && sid==id && baseline==s.peak(70) && end==maximum);
    }
 }
 int dummy;assert(!(r>>dummy)&&r.eof()&&f.peek()==EOF);
 auto &root=cert.at(states.at(0).eligible.at(0)-1);
 assert(root.j==0 && root.box==vector<Grid>({Grid{1,1}}));
 cout<<"Loaded "<<loaded<<" cells, "<<columns<<" incoming arcs, "<<nbox<<" vectors and "<<nword<<" packed entries.\n"<<flush;
 for(int t=1;t<=70;t++)for(int p:order[t]){
   if(headroom[p]<0)continue;
   auto &v=vertices[p];auto &s=states[v.id];auto &c=cert[p];
   int m=s.masks.size(),n=c.incoming.size();
   map<pair<int,unsigned>,int> loc;
   for(int i=0;i<n;i++)loc[c.incoming[i]]=i;
   for(auto e:v.prev){
      if(e.ceiling-s.allowance[t]+headroom[p]<threshold)continue;
      auto &b=cert.at(e.past);if(b.box.empty())continue;
      auto &matrix=maps.at(e.op).projections;
      assert((int)matrix.size()==m);
      bool any=false;
      Grid image(m);
      auto where=loc.find({b.j,e.op});
      for(auto &x:b.box){
         tried++;
         for(int d=0;d<m;d++){
            int val=0;
            for(int q:matrix[d])val+=x.at(q);
            image[d]=min<int>(val,s.H(d,t));
         }
         if(image.back()+headroom[p]<threshold)continue;
         any=true;
         assert(where!=loc.end());int col=where->second;
         for(int d=0;d<m;d++)assert(c.upper.at((d+1)*n+col)>=image[d]);
         bool found=false;
         for(auto&y:c.box){
           bool ok=true;
           for(int d=0;d<m;d++)if(y[d]<image[d]){ok=false;break;}
           if(ok){found=true;break;}
         }
         assert(found);passed++;
      }
      needed+=any;
   }
 }
 cout<<"Examined "<<tried<<" extensions. Confirmed coverage and packed columns on "<<passed<<" required transfers in "<<needed<<" arcs.\n";
 assert(needed==columns && terminal==19144);
 cout<<"The complete "<<terminal<<"-entry roster agrees.\n";
}
int main(int argc,char**argv){
 assert(argc==2);threshold=421;
 read_cache(".");verify_cache();verify_front(argv[1]);
}
