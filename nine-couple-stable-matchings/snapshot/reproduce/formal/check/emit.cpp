// Write one compressed proof tree per job using the original edge order.
#include "model.hpp"
#include "rn.hpp"
#include "orbits.hpp"
#include "fast.hpp"
#include <omp.h>
#include <zstd.h>
struct Job { int id,score,len; Ports order; vector<Step> word; Orbits group; };
vector<Job> jobs;
struct Rec {
 vector<char> z;
 uint32_t count=0,live=0;
 void pack(const vector<uint32_t>&w){
   assert(!w.empty() && w.size()<=UINT32_MAX);
   count=w.size();
   size_t n=w.size()*4;
   z.resize(ZSTD_compressBound(n));
   auto s=ZSTD_compress(z.data(),z.size(),w.data(),n,2);
   assert(!ZSTD_isError(s) && s<=UINT32_MAX);
   z.resize(s);z.shrink_to_fit();
 }
 void put(ofstream&f){
   uint32_t a[]={count,live,(uint32_t)z.size()};
   f.write((char*)a,sizeof(a)); f.write(z.data(),z.size());assert(f.good());
 }
};
thread_local vector<uint32_t> word;
thread_local uint32_t live;
template<bool ahead>
void tree(int id,int m,Ports p,int sep,int prev){
 const int t=cell[Gs[id].c].t;
 size_t start=word.size();word.push_back(0);
 if constexpr(ahead){
    if(t>=sep||t==cost_limit){
      jobs.push_back({id,m,msteps,p,{steps,steps+msteps},iso[msteps]});
      return;
    }
 }else{
    if(!fastLayer(prev,t))return;
    ++live;
    assert(t<cost_limit);
 }
 uint32_t a=1;
 const int d=msteps;
 for(auto e:Gs[id].edges){
    if(m+e.d+Gs[e.to].g<goal)break;
    for(auto& x:wire[e.op])if(orbit(x,e.op)){
       assert(a<UINT32_MAX);++a;
       auto q=applyWire(x,p);
       tree<ahead>(e.to,m+e.d,q,sep,d);
       msteps=d;
    }
 }
 word[start]=a;
}
int main(int argc,char**argv){
 assert(argc==4);
 int cost=atoi(argv[1]),threads=atoi(argv[2]);assert(cost>=0&&cost<=72);
 compress(421,cost);precalc();symInit();
 tree<true>(0,1,{{0,1,2,3,4,5,6,7,8}},15,0);
 Rec head;head.pack(word);head.live=head.count-jobs.size();word.clear();
 int n=jobs.size(),done=0;
 vector<Rec> out(n);
 cerr<<"front "<<n<<" "<<head.count<<" "<<cpu()<<endl;
#pragma omp parallel num_threads(threads)
 {
    seed();
#pragma omp for schedule(dynamic,1)
    for(int i=0;i<n;++i){
       auto&j=jobs[i];msteps=j.len;iso[msteps]=j.group;copy(j.word.begin(),j.word.end(),steps);
       word.clear();live=0;
       tree<false>(j.id,j.score,j.order,15,0);
       Rec&r=out[i];r.live=live;r.pack(word);
#pragma omp critical
       {
          cout<<i<<" "<<j.id<<" "<<j.score<<" "<<r.count<<" "<<r.live<<" "<<r.z.size()<<"\n";
          if(++done%500==0){cout.flush();cerr<<"progress "<<done<<" "<<cpu()<<endl;}
       }
    }
 }
 assert(n==done && cout.good());
 ofstream f(argv[3],ios::binary);assert(f.good());
 uint32_t hdr[]={0x4a394d31u,uint32_t(cost),421,15,uint32_t(n)};
 f.write((char*)hdr,sizeof(hdr));head.put(f);
 uint64_t nodes=0,open=0;
 for(auto&r:out){nodes+=r.count;open+=r.live;r.put(f);}
 f.close();assert(f.good());
 cerr<<"done "<<cost<<" "<<n<<" "<<nodes<<" "<<open<<" "<<cpu()<<endl;
}
