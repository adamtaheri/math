// Check all proper row majorizations independently of the order,
// aligned batches, and widths in the table construction. The supplied
// local restriction upper limits are inputs for this check.
#include "proper.inc"
int main(){
 read_cache(".");
 Nat total=0,live=0,rows=0;
 for(auto&s:states)if(s.first<=72){
    assert(s.limits.size()==s.masks.size());
    for(int i=0;i+1<(int)s.masks.size();i++){
       for(int t=0;t<=72;t++)assert(s.H(i,t)<=85 && s.H(i,t)<=s.limits[i]);
    }
 }
 for(auto&s:states)if(s.first<=72){
   int counts[10]={};
   for(int c=2;c<=9;c++)for(int t=0;t+c<=72;t++)counts[c]+=s.peak(t)>0;
   for(auto e:s.next){
      auto&d=states[e.target];auto&op=maps[e.operation];
      assert(d.cost>=2 && d.cost<=9);
      int c=d.cost;
      word top[72];for(int t=0;t<72;t++)top[t]=(t+c>72?65535:0);
      int w=d.masks.size()-1;
      rows+=w;
      total+=Nat(w)*(73-c);
      live+=Nat(w)*counts[c];
      auto* u=s.values.data();auto*v=d.values.data()+c;
      for(int i=0;i<w;i++){
         word sum[72]={};
         auto &row=op.projections[i];assert(row.size()<=16);
         for(int j:row){
           assert(j+1<(int)s.masks.size());
           auto* x=u+(j+1)*stride;
           for(int t=0;t<72;t++)sum[t]+=x[t];
         }
         int limit=d.limits[i];assert(0<=limit&&limit<=65535);
         auto* y=v+(i+1)*stride;
         unsigned bad=0;
         for(int t=0;t<72;t++)bad|=(min<word>(sum[t],word(limit))>max(y[t],top[t]));
         assert(!bad);
      }
   }
 }
 cout<<"Checked "<<rows<<" proper rows, "<<total<<" in-budget inequalities including "<<live<<" live inputs.\n";
}
