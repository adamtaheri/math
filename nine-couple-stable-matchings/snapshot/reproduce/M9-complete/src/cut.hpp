#include "core.hpp"
struct Branch {int to,op,need;};
struct Cell{
  int t,id,m,g;
  vector<Branch> out;
  bool live=true;
};
deque<Cell> cell;
int goal;
void cut(int minimum){
 goal=minimum;
 ifstream f("cost.bin",ios::binary);
 assert(f.read((char*)gain.data(),gain.size()*sizeof(G)));
 vector<array<int,73>> pos(nodes.size());
 for(int t=0;t<=72;t++){
    for(int i=0;i<(int)nodes.size();i++){
       auto& x=nodes[i];if(x.first>t||!x.full()[t])continue;
       if(x.full()[t]+gain[i][t]<goal)continue;
       pos[i][t]=cell.size()+1;
       cell.push_back({t,i,x.full()[t],gain[i][t]});
    }
 }
 assert(!cell.empty() && cell.front().id==0 && cell.front().t==0);
 cerr<<"active "<<cell.size()<<" "<<cpu()<<endl;
 long long arc=0;
 for(auto&a:cell){
    auto&x=nodes[a.id];
    for(auto e:x.arcs){
       int t=a.t+nodes[e.to].cost;
       if(t>72)continue;
       int dst=pos[e.to][t]-1;
       if(dst<0)continue;
       int val=score(a.id,a.t,e);
       if(val<goal)continue;
       assert(val<=a.m+a.g);
       a.out.push_back({dst,(int)e.map,goal-val+a.m});arc++;
    }
    a.out.shrink_to_fit();
 }
 cerr<<"critical "<<arc<<" "<<cpu()<<endl;
 for(auto&x:nodes)vector<Edge>().swap(x.arcs);
}
void back(){
 long long n=0,arcs=0;
 for(int j=cell.size()-1;j>=0;j--){
   auto&a=cell[j];
   if(!a.live)continue;
   auto&x=nodes[a.id];int hi=0,w=0;
   for(auto e:a.out){
     auto&b=cell[e.to]; if(!b.live)continue;
     int v=score(a.id,a.t,Edge{unsigned(b.id),unsigned(e.op)});
     if(v<goal)continue;
     hi=max(hi,v-a.m);
     e.need=goal-v+a.m;a.out[w++]=e;
   }
   a.out.resize(w);arcs+=w;
   gain[a.id][a.t]=a.g=hi;
   if(a.g+a.m<goal)a.live=false;
   n+=a.live;
 }
 cerr<<"tight "<<n<<" "<<arcs<<" "<<cell.front().m+cell.front().g<<" "<<cpu()<<endl;
}
