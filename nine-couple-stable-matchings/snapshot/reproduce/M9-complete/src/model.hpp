#include "front.hpp"
struct ArcR {int to,op;vector<B> rule;};
struct StepArc{int to,op,d;};
struct State{int c,m=0,g=-10000; vector<StepArc> edges;};
using LL=long long;
vector<State> Gs;
vector<int> order;
void compress(int goal0,int K){
 exactcut(goal0,K);
 struct V {
 vector<ArcR> next;
 vector<int> idx;
 vector<U>lim;
 vector<B> lut;
 unordered_map<string,int> best;
};
vector<V> T(cell.size());
 for(int j=cell.size()-1;j>=0;--j){
  auto &c=cell[j]; if(!c.live)continue;
  V &u=T[j];auto&n=nodes[c.id];
  int z=n.z();
  bool need[256]={}; need[z]=true;
  for(auto&a:c.out){
   auto&v=T[a.to]; auto&p=ops[a.op].input;
   int off=0,row=1; ArcR arc{a.to,a.op,{}};
   for(int i:v.idx){
    while(row<i){off+=p[off]+1;++row;}
    int count=p[off]-(i==v.idx.back());
    arc.rule.push_back(count);
    for(int k=1;k<=count;k++){int r=p[off+k];assert(r<z);need[r]=true;arc.rule.push_back(r);}
   }
   u.next.push_back(move(arc));
  }
  u.lut.resize(z+1);
  for(int r=1;r<=z;r++)if(need[r]){
    u.lut[r]=u.idx.size();u.idx.push_back(r);u.lim.push_back(n.data[r*STRIDE+c.t]);
  }
  for(auto &a:u.next){
    for(int i=0;i<(int)a.rule.size();){
      int r=a.rule[i++];while(r--)a.rule[i]=u.lut[a.rule[i]],i++;
    }
  }
 }
 Gs.reserve(1400000);
 LL trials=0,arcs=0,removed=0;
 T[0].best.emplace(string(T[0].idx.size()-1,1),0);
 Gs.push_back({0,1});
 for(int j=0;j<(int)cell.size();++j){
   auto &c=cell[j]; if(!c.live)continue;V &u=T[j];
   for(auto& [x,id]:u.best)order.push_back(id);
   for(auto &a:u.next){
     auto &v=T[a.to];auto &d=cell[a.to];
     int dim=v.idx.size()-1;
     bool used=false;
     int req=goal0-d.g;
     string key(dim,0);
     for(auto& [x,id]:u.best){
       ++trials;
       auto*p=a.rule.data();int iy=0;
       for(;iy<dim;iy++){
          int r=*p++,y=0;while(r--)y+=B(x[*p++]);
          if(y>v.lim[iy])break;
          key[iy]=y;
       }
       if(iy<dim){removed++;continue;}
       int r=*p++,s=Gs[id].m;while(r--)s+=B(x[*p++]);
       assert(s<=d.m);
       if(s<req)continue;
       used=true;
       auto [loc,fresh]=v.best.try_emplace(key,Gs.size());int k=loc->second;
       if(fresh) Gs.push_back({a.to,s});
       else Gs[k].m=max(Gs[k].m,s);
       Gs[id].edges.push_back({k,a.op,s-Gs[id].m});arcs++;
     }
   }
   u=V();
 }
 assert(order.size()==Gs.size());
 cerr<<"numerical "<<K<<" states "<<Gs.size()<<" trials "<<trials<<" arcs "<<arcs<<" cpu "<<cpu()<<endl;
 LL kept=0,links=0;int ends=0;
 for(int i=order.size()-1;i>=0;i--){
   auto &s=Gs[order[i]];
   if(cell[s.c].t==K){s.g=0;ends++;}
   int w=0;
   for(auto e:s.edges){
    int g=Gs[e.to].g+e.d;
    if(s.m+g<goal)continue;
    s.edges[w++]=e;s.g=max(s.g,g);
   }
   s.edges.resize(w);s.edges.shrink_to_fit();
   kept+=s.m+s.g>=goal;links+=w;
 }
 cerr<<"swept "<<kept<<" "<<links<<" ends "<<ends<<" max "<<Gs[0].g+1<<" cpu "<<cpu()<<endl;
}
