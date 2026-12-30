#include "model.hpp"
#include "rn.hpp"
#include "orbits.hpp"
#include "fast.hpp"
#include <omp.h>
struct Job{
 int id,score,len;Ports order;
 vector<Step> word;
 Orbits group;
};
vector<Job> jobs;
struct Stat{
 LL visits=0,ok=0,tests=0,roots=0,keys=0;
 int best=0;
};
int target;
thread_local Stat stat_;
void expand(int id,int score,Ports old,int prior=0){
 const State &s=Gs[id];int t=cell[s.c].t;int orig=msteps;
 stat_.visits++;
 if(!fastLayer(prior,t))return;
 stat_.ok++;
 if(t==cost_limit){
    stat_.roots++;stat_.best=max(stat_.best,score);
    if(score>=421){
#pragma omp critical
      {
       cerr<<"candidate "<<score<<" "<<t;
       for(int l=0;l<msteps;l++){
        cerr<<" ";for(int h=0;h<steps[l].k;h++)cerr<<steps[l].port[h];
       }
       cerr<<endl;exit(10);
      }
    }
    return;
 }
 for(auto e:s.edges){
  stat_.tests++;
  if(score+e.d+Gs[e.to].g<goal)break;
  for(const auto &a:wire[e.op]){
    if(!orbit(a,e.op))continue;
    auto nw=applyWire(a,old);expand(e.to,score+e.d,nw,orig);msteps=orig;
  }
 }
}
void split(int id,int score,Ports old){
 auto &s=Gs[id];int t=cell[s.c].t;
 if(t>=target||t==cost_limit){jobs.push_back({id,score,msteps,old,{steps,steps+msteps},iso[msteps]});return;}
 int orig=msteps;
 for(auto e:s.edges){
   if(score+e.d+Gs[e.to].g<goal)break;
   for(const auto&a:wire[e.op]){
    if(!orbit(a,e.op))continue;
     auto nw=applyWire(a,old);split(e.to,score+e.d,nw);msteps=orig;
   }
 }
}
int main(int argc,char**argv){
 assert(argc==6);
 int workers=atoi(argv[4]),limit=atoi(argv[5]);target=atoi(argv[3]);
 assert(1<=workers&&workers<=4&&limit>=0&&target>=2&&target<=22);
 compress(atoi(argv[1]),atoi(argv[2]));precalc();symInit();
 split(0,1,{{0,1,2,3,4,5,6,7,8}});
 int n=jobs.size(),completed=0;
 cerr<<"jobs "<<n<<" "<<cpu()<<endl;
 vector<Stat> st(n);
 if(limit)n=min(n,limit);
#pragma omp parallel num_threads(workers)
 {
  seed();
#pragma omp for schedule(dynamic,1)
  for(int j=0;j<n;j++){
    auto &q=jobs[j];msteps=q.len;iso[msteps]=q.group;copy(q.word.begin(),q.word.end(),steps);
    stat_={};expand(q.id,q.score,q.order);st[j]=stat_;
#pragma omp critical
    {
     auto &r=st[j];
     cout<<j<<" "<<q.id<<" "<<q.score<<" "<<r.visits<<" "<<r.ok<<" "<<r.tests<<" "<<r.roots<<" "<<r.best<<"\n";
     if(++completed%500==0){cout.flush();cerr<<"step "<<completed<<" "<<cpu()<<endl;}
    }
  }
 }
 cout.flush();assert(completed==n&&cout.good());
 Stat sum;
 for(int i=0;i<n;i++){
   auto&r=st[i];assert(r.visits&&r.ok<=r.visits);sum.visits+=r.visits;sum.ok+=r.ok;sum.tests+=r.tests;sum.roots+=r.roots;sum.best=max(sum.best,r.best);
 }
 cerr<<(completed==int(jobs.size())?"complete ":"partial ")<<goal<<" "<<cost_limit<<" "<<n<<" "<<sum.visits<<" "<<sum.ok<<" "<<sum.tests<<" "<<sum.roots<<" "<<sum.best<<" "<<cpu()<<endl;
}
