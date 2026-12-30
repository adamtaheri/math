// Separate replay with explicit incidence enumeration using ordered target slots.
#include <bits/stdc++.h>
#include <omp.h>
#include "model.hpp"
#include <zstd.h>
#include "checkroute.hpp"
namespace chk {
using namespace std;
using Byte=unsigned char;
using Slots=array<Byte,9>;
using Group=vector<Slots>;
static constexpr Slots id={0,1,2,3,4,5,6,7,8};
struct Layout {
  int n,m,b;
  Slots source;
  int gate[4]={};
  Slots column[8]={};
  array<Slots,4> sorted{};
  bool equalCols=false;
};
vector<vector<Layout>> layers;
void buildLayouts(){
 layers.resize(ops.size());
 int ntypes=0;
 for(size_t code=0;code<ops.size();code++){
  const string&key=ops[code].key;
  int n=key.find(char(0)),m=key.find(char(0),n+1)-n-1;
  assert(1<=n&&n<=8&&1<=m&&m<=8&&key.size()==size_t(2*n+m+2));
  Layout x{};x.n=n;x.m=m;
  int lo[9]={},hi[9]={},group[9],dest[9],nslot=0;
  for(int i=0;i<n;i++)
   for(int j=0;j<key[i];j++)group[nslot++]=i;
  assert(nslot==9);
  int start=0;
  for(int j=0;j<m;j++){
    int size=key[n+1+j]-10;
    lo[j]=start;start+=abs(size);hi[j]=start;
    if(size<0){assert(x.b==j&&x.b<4);x.gate[x.b++]=((1<<-size)-1)<<lo[j];}
  }
  assert(start==9);
  auto go=[&](auto&&self,int s,int used)->void{
    if(s==9){
      copy_n(x.column,x.b,x.sorted.begin());
      sort(x.sorted.begin(),x.sorted.begin()+x.b);
      x.equalCols=adjacent_find(x.sorted.begin(),x.sorted.begin()+x.b)!=x.sorted.begin()+x.b;
      layers[code].push_back(x);++ntypes;return;
    }
    int i=group[s];
    int mask=Byte(key[n+m+2+i]);
    bool last=(s==8||group[s+1]!=i);
    int j0=(s>0&&group[s-1]==i?dest[s-1]:0);
    for(int j=j0;j<m;j++)if((mask>>j&1)&&lo[j]<hi[j]){
      int got=used|(1<<j);
      if(last&&got!=mask)continue;
      dest[s]=j;x.source[lo[j]++]=s;x.column[j][7-i]++;
      self(self,s+1,last?0:got);
      x.column[j][7-i]--;--lo[j];
    }
  };
  go(go,0,0);
  assert(!layers[code].empty());
  // In a source, a lexicographically earlier slot sequence has *more*
  // entries in the first differing destination.
  reverse(layers[code].begin(),layers[code].end());
 }
 cerr<<"layouts "<<ntypes<<" "<<cpu()<<endl;
}
thread_local Group groups[37];
// Keep the lexicographically smallest sorted list of columns, comparing
// old groups from highest index to lowest, as in the primary traversal.
bool representative(const Layout& x,int d){
 const auto &prev=groups[d];auto &next=groups[d+x.b];
 if(prev.size()==1&&!x.equalCols){next.assign(1,id);return true;}
 next.clear();
 for(const Slots &p:prev){
    Slots moved[8]={};
    for(int j=0;j<x.m;++j)for(int i=0;i<x.n;++i)moved[j][7-p[i]]=x.column[j][7-i];
    array<Slots,4> key{};
    copy_n(moved,x.b,key.begin());sort(key.begin(),key.begin()+x.b);
    if(key<x.sorted)return false;
    if(key>x.sorted)continue;
    Slots q=id;
    auto assign=[&](auto&&self,int j,int seen)->void{
      if(j==x.m){next.push_back(q);return;}
      for(int k=0;k<x.m;k++)if((j<x.b)==(k<x.b)&&!(seen>>k&1)&&x.column[k]==moved[j]){
        q[j]=k;self(self,j+1,seen|(1<<k));
      }
    };
    assign(assign,0,0);
 }
 sort(next.begin(),next.end());
 next.erase(unique(next.begin(),next.end()),next.end());
 assert(!next.empty()&&next.front()==id);
 return true;
}
struct Task{int vertex,score,len; Slots current;Group active;vector<int> prefix;};
vector<Task> roster;
thread_local int masks[36];
thread_local vector<uint32_t> tape;
thread_local size_t ptr,ones;
struct Block {
    uint32_t n,m;
    vector<char> data;
    void read(ifstream&f){
        uint32_t a[3];assert(f.read((char*)a,12));
        n=a[0];m=a[1];
        assert(n&&m<=n&&n<=150000000&&a[2]<=200000000);
        data.resize(a[2]);assert(f.read(data.data(),a[2]));
    }
    void start()const{
        tape.resize(n);
        assert(ZSTD_decompress(tape.data(),size_t(n)*4,data.data(),data.size())==size_t(n)*4);
        ptr=ones=0;
    }
    void finish()const{assert(ptr==n&&ones==m);}
};
// Always validate zeroes by physical impossibility. Arity words cannot
// alter the numerical successors, their order or the underlying wiring.
template<bool split>
void visit(int v,int score,int d,Slots order){
    auto&s=Gs[v];
    int t=cell[s.c].t;
    assert(ptr<tape.size());uint32_t a=tape[ptr++];
    if constexpr(split){
      if(t>=15||t==cost_limit){
        assert(a==0);roster.push_back({v,score,d,order,groups[d],{masks,masks+d}});return;
      }
    }
    assert(a&&t<cost_limit);++ones;
    uint32_t expected=1;
    for(auto &e:s.edges){
      if(score+e.d+Gs[e.to].g<421)break;
      for(const auto &x:layers[e.op]){
        assert(d+x.b<=36);
        if(!representative(x,d))continue;
        ++expected;
        Slots u;
        for(int i=0;i<9;i++)u[i]=order[x.source[i]];
        for(int b=0;b<x.b;b++){
           int m=0;
           for(int z=x.gate[b];z;z&=z-1)m|=1<<u[__builtin_ctz(z)];
           masks[d+b]=m;
        }
        if constexpr(!split){
           if(!routing::extend(d,d+x.b,masks)){
              assert(ptr<tape.size()&&tape[ptr++]==0);
              continue;
           }
        }
        visit<split>(e.to,score+e.d,d+x.b,u);
      }
    }
    assert(a==expected);
}
int run(int argc,char**argv){
 assert(argc==4);
 int K=atoi(argv[1]),threads=atoi(argv[2]);
 ifstream f(argv[3],ios::binary);
 uint32_t h[5];assert(f.read((char*)h,20));
 assert(h[0]==0x4a394d31u&&h[1]==uint32_t(K)&&K<=72&&h[2]==421&&h[3]==15);
 Block initial;initial.read(f);
 compress(421,K);
 for(auto&s:Gs){
    auto gain=[](auto e){return Gs[e.to].g+e.d;};
    sort(s.edges.begin(),s.edges.end(),[&](auto x,auto y){return gain(x)>gain(y);});
    int last=INT_MAX;
    for(auto e:s.edges){
       assert(gain(e)<=last&&cell[s.c].t<cell[Gs[e.to].c].t);
       last=gain(e);
    }
 }
 buildLayouts();groups[0]={id};initial.start();
 visit<true>(0,1,0,id);initial.finish();
 assert(roster.size()==h[4]&&roster.size()==initial.n-initial.m);
 vector<Block> blocks(roster.size());
 for(auto &b:blocks)b.read(f);
 assert(f.peek()==EOF&&!f.bad());
 cerr<<"roster "<<roster.size()<<" "<<initial.n<<" "<<cpu()<<endl;
 vector<unsigned char> checked(roster.size());int done=0;
#pragma omp parallel num_threads(threads)
 {
    routing::seed();
#pragma omp for schedule(dynamic,1)
    for(int i=0;i<(int)roster.size();++i){
       const auto& q=roster[i];
       copy(q.prefix.begin(),q.prefix.end(),masks);groups[q.len]=q.active;
       auto&b=blocks[i];b.start();
       if(routing::extend(0,q.len,masks))visit<false>(q.vertex,q.score,q.len,q.current);
       else assert(ptr<tape.size()&&tape[ptr++]==0);
       b.finish();checked[i]=1;
#pragma omp critical
       {
          if(++done%1000==0)cerr<<"progress "<<done<<" "<<cpu()<<endl;
       }
    }
 }
 assert(done==(int)roster.size());
 uint64_t total=0,opened=0;
 for(int i=0;i<done;i++){
    assert(checked[i]==1);
    auto&r=roster[i];auto&b=blocks[i];
    total+=b.n;opened+=b.m;
    cout<<i<<" "<<r.vertex<<" "<<r.score<<" "<<b.n<<" "<<b.m<<"\n";
 }
 cout.flush();assert(cout.good());
 cerr<<"PASS "<<K<<" "<<done<<" "<<total<<" "<<opened<<" "<<cpu()<<endl;
 return 0;
}
}
int main(int argc,char**argv){return chk::run(argc,argv);}
