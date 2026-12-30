// Permutations of live groups induced by automorphisms of the whole prefix gate DAG.
// Encode the images of eight possible groups in a 32-bit word.
using Perm=uint32_t;
constexpr Perm ID=0x76543210;
struct Orbits {vector<Perm> p{ID};};
struct Sym { int m=0,n=0,r=0;unsigned orig[8]={},sorted[4]={}; bool dup=false;
 void init(const Wiring &a,int op){
  auto&key=ops[op].key;m=key.find(char(0));n=key.find(char(0),m+1)-m-1;r=a.n;
  int src[9]={},l=0;
  for(int i=0;i<m;i++)for(int j=0;j<key[i];j++)src[l++]=i;
  for(int j=0;j<n;j++)for(int k=a.r[j];k<a.r[j+1];k++)orig[j]+=1u<<(4*src[a.seq[k]]);
  copy_n(orig,r,sorted);sort(sorted,sorted+r);
  dup=adjacent_find(sorted,sorted+r)!=sorted+r;
 }
 bool advance(const Orbits&g,Orbits&h)const{
  if(!dup&&g.p.size()==1){h.p.resize(1);h.p[0]=ID;return true;}
  h.p.clear();
  for(auto perm:g.p){
   unsigned moved[8]={},srt[4];
   for(int j=0;j<n;j++)for(int i=0;i<m;i++)moved[j]|=((orig[j]>>(4*i))&15u)<<(4*((perm>>(4*i))&15));
   copy_n(moved,r,srt);sort(srt,srt+r);
   int cmp=0;for(int j=0;j<r&&!cmp;j++)cmp=(srt[j]>sorted[j])-(srt[j]<sorted[j]);
   if(cmp<0)return false;
   if(cmp>0)continue;
   auto rec=[&](auto self,int j,int used,Perm p)->void{
    if(j==n){h.p.push_back(p);return;}
    for(int k=(j<r?0:r);k<(j<r?r:n);k++)if(!(used>>k&1)&&orig[k]==moved[j])
      self(self,j+1,used|(1<<k),(p&~(15u<<(4*j)))|(unsigned(k)<<(4*j)));
   };
   rec(rec,0,0,ID);
  }
  sort(h.p.begin(),h.p.end());h.p.erase(unique(h.p.begin(),h.p.end()),h.p.end());
  assert(find(h.p.begin(),h.p.end(),ID)!=h.p.end());
  return true;
 }
};
vector<vector<Sym>> syms;
void symInit(){
 syms.resize(wire.size());
 for(int op=0;op<(int)wire.size();op++){
  syms[op].resize(wire[op].size());
  for(int i=0;i<(int)wire[op].size();i++)syms[op][i].init(wire[op][i],op);
 }
}
thread_local Orbits iso[37];
bool orbit(const Wiring&a,int op){return syms[op][&a-wire[op].data()].advance(iso[msteps],iso[msteps+a.n]);}
