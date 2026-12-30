// Check the exact global necessary inequalities from the unfiltered graph.
// No reliance on broad cost.bin for deciding which edges require attention.
#include "front.hpp"
using TimeMask=unsigned __int128;
int main(int argc,char**argv){
 assert(argc==2);int K=atoi(argv[1]);
 exactcut(421,K);
 vector<Front>().swap(F);
 vector<Node>().swap(nodes);
 vector<Map>().swap(ops);
 vector<G>().swap(gain);
 load();
 vector<TimeMask> live(nodes.size(),0),reachable(nodes.size(),0);
 vector<array<int,73>> slot(nodes.size());
 for(int j=0;j<int(cell.size());j++){
  const auto &x=cell[j];if(!x.live)continue;
  assert(!slot[x.id][x.t]&&x.t<=K&&x.m==nodes[x.id].full()[x.t]&&x.m>=1);
  live[x.id]|=TimeMask(1)<<x.t;
  slot[x.id][x.t]=j+1;
 }
 for(int i=0;i<int(nodes.size());i++){
   auto&n=nodes[i];
   if(n.first>K)continue;
   if(n.full()[K]>=421)assert(slot[i][K]);
   for(int u=0;u<=K;u++)if(n.full()[u])reachable[i]|=TimeMask(1)<<u;
 }
 uint64_t possible=0,needed=0,edges=0;
 for(int i=0;i<int(nodes.size());i++){
   auto& a=nodes[i];if(!reachable[i])continue;
   array<vector<pair<int,int>>,73> want;
   for(auto e:a.arcs){
     auto &b=nodes[e.to];int cost=b.cost;
     ++edges;
     auto mask=reachable[i] & (live[e.to]>>cost);
     if(!mask)continue;
     auto &o=ops[e.map];
     auto p=o.input.data()+o.last;
     for(;mask;mask&=mask-1){
       int t=uint64_t(mask)?__builtin_ctzll(uint64_t(mask)):64+__builtin_ctzll(uint64_t(mask>>64));
       ++possible;
       int dst=slot[e.to][t+cost]-1;
       assert(dst>=0&&cell[dst].live);
       int g=cell[dst].g;
       for(int k=1;k<*p;k++)g+=a.data[STRIDE*p[k]+t];
       if(a.full()[t]+g<421)continue;
       ++needed;
       int src=slot[i][t]-1;
       assert(src>=0&&cell[src].live&&cell[src].g>=g);
       want[t].emplace_back(dst,e.map);
     }
   }
   for(int t=0;t<=K;t++)if(slot[i][t]){
     vector<pair<int,int>> got;
     for(auto e:cell[slot[i][t]-1].out)got.emplace_back(e.to,e.op);
     sort(got.begin(),got.end());sort(want[t].begin(),want[t].end());
     assert(includes(got.begin(),got.end(),want[t].begin(),want[t].end()));
   }
 }
 cout<<"PASS exact "<<K<<" scanned "<<edges<<" edges, "<<possible<<" eligible predecessor tests, "<<needed<<" required instances"<<endl;
}
