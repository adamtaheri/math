// A disjoint layer of swaps is legal exactly when every directed cell it
// requests is unused. These tests can all precede all the transfers.
struct Switch {
 Mat rowA,colA,newbits;
 int d;
};
inline void nextTick(){
 if(!++tick){for(auto &e:table)e.mark=0;++tick;}
}
bool fastLayer(int first,int T){
 if(first==0||msteps==first||steps[first].k!=2||msteps==first+1)return extend(first,T);
 Mat mask=0;
 Switch sw[4];int n=msteps-first;
 assert(n<=4);
 for(int j=0;j<n;j++){
  auto &s=steps[first+j];assert(s.k==2);
  int l=s.port[0],r=s.port[1];
  if(l>r)swap(l,r);
  sw[j]={row<<(9*l),col<<l,(Mat(1)<<(9*l+r))|(Mat(1)<<(9*r+l)),r-l};
  mask|=sw[j].newbits;
 }
 auto &final=ways[msteps];
 nextTick();final.clear();
 auto rec=[&](auto self,int j,Mat x,Mat y)->void{
   if(j==n){push(final,x|mask,y|mask);return;}
   auto &g=sw[j];
   self(self,j+1,exchange(x,g.rowA,9*g.d),exchange(y,g.colA,g.d));
   if(x!=y)self(self,j+1,exchange(x,g.colA,g.d),exchange(y,g.rowA,9*g.d));
 };
 for(auto &u:ways[first])if(!(u.b&mask))rec(rec,0,u.b,u.r);
 return !final.empty();
}
