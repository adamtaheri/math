// Independent backwards threshold and partner routing audit of fast.cpp.
#define main skip_forward_main
#include "fast.cpp"
#undef main
using Mask=uint16_t;
struct Status {
 int token[N],seen[N];
};
struct Step{int k,port[N];};
Step steps[100];
int msteps;
long long nrout=0,nhist=0,ncheck=0;
bool route(int i,const Status& in){
 if(i==msteps)return true;
 nrout++;
 Step& s=steps[i];
 if(s.k==2){
    int a=s.port[0],b=s.port[1];
    int u=in.token[a],v=in.token[b];
    if((in.seen[a]&v)||(in.seen[b]&u))return false;
    Status w=in;
    w.seen[a]|=v;w.seen[b]|=u;
    w.token[a]=v;w.token[b]=u;
    if(route(i+1,w))return true;
    if(in.seen[a]==u && in.seen[b]==v)return false;
    swap(w.seen[a],w.seen[b]);swap(w.token[a],w.token[b]);
    return route(i+1,w);
 }
 int k=s.k,p[N],q[N];
 iota(p,p+k,0);
 do{
    Status x=in;bool ok=true;
    for(int j=0;j<k;j++){
        int a=s.port[p[j]],b=s.port[p[(j+1)%k]];
        if(in.seen[a]&in.token[b]){ok=false;break;}
        x.token[a]=in.token[b];x.seen[a]|=x.token[a];
    }
    if(!ok)continue;
    iota(q,q+k,0);
    do{
        Status y=x;
        for(int j=0;j<k;j++){
           int a=s.port[j],b=s.port[q[j]];
           y.seen[a]=x.seen[b];y.token[a]=x.token[b];
        }
        if(route(i+1,y))return true;
    }while(next_permutation(q,q+k));
 }while(next_permutation(p+1,p+k));
 return false;
}
vector<pair<int,Arc const*>> path;
bool possible(){
 int carry[N],old[N];iota(carry,carry+N,0);msteps=0;
 for(int i=path.size()-1;i>=0;--i){
    auto [id,arc]=path[i];auto& node=graph[id];
    copy(carry,carry+N,old);
    for(int j=0;j<N;++j)carry[j]=old[perms[arc->perm][j]];
    for(int g:node.key.g)if(g&node.key.marked){
       Step& s=steps[msteps++];s.k=0;
       for(int a=g;a;a&=a-1)s.port[s.k++]=carry[low(a)];
    }
 }
 Status initial;
 for(int j=0;j<N;j++)initial.token[j]=initial.seen[j]=1<<j;
 return route(0,initial);
}
int target=239,total;
map<pair<int,int>,pair<int,int>> tally;
void visit(int id,int t,int *mult){
 auto& node=graph[id];
 int len=node.dom.size();
 if(t==0){
    assert(id==0);
    int exact=accumulate(mult+1,mult+1+len,0);
    if(exact<target)return;
    nhist++;
    auto& entry=tally[{total,exact}];entry.first++;
    if(possible()){entry.second++; cout<<"accept "<<total<<" "<<exact; for(int k=0;k<msteps;k++){int mask=0;for(int j=0;j<steps[k].k;j++)mask|=1<<steps[k].port[j];cout<<" "<<mask;}cout<<"\n";}
    return;
 }
 for(auto& arc:node.in){
    auto& src=graph[arc.from];int b=t-pop(arc.e);
    if(b<src.first)continue;
    U* v=src.v(b);
    if(!v[1])continue;
    ncheck++;
    int out[256]={},ub=0;
    auto p=arc.upd.data();
    for(int j=1;j<=len;j++){
        int cnt=*p++,m=mult[j];
        if(!m){p+=cnt;continue;}
        for(int k=0;k<cnt;k++){int z=*p++;out[z]+=m;ub+=m*v[z];}
    }
    if(ub<target)continue;
    path.emplace_back(id,&arc);
    visit(arc.from,b,out);
    path.pop_back();
 }
}
int main(int argc,char**argv){
 if(argc>1)target=atoi(argv[1]);
 build();
 int ix=0;
 for(total=0;total<=T;total++){
    for(int id=0;id<(int)graph.size();++id){
      auto& node=graph[id];
      int len=node.dom.size();
      if(node.first>total||node.v(total)[len]<target)continue;
      int init[256]={};init[len]=1;
      visit(id,total,init);
    }
    if(bounds[total]>=target)cerr<<"results "<<total<<" "<<nhist<<" "<<ncheck<<" "<<nrout<<" time "<<clock()*1./CLOCKS_PER_SEC<<endl;
 }
 for(auto [k,v]:tally)cout<<"paths "<<k.first<<" "<<k.second<<" "<<v.first<<" "<<v.second<<endl;
}
