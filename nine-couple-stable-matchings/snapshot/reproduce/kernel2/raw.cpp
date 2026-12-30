#include "model.hpp"

int main(){
 compress(421,62);
 for(size_t i=0;i<Gs.size();++i){
  auto &s=Gs[i];
  cout<<"N "<<i<<" "<<cell[s.c].t<<" "<<s.m<<" "<<s.g<<" "<<s.edges.size()<<"\n";
  for(auto &e:s.edges){
    auto &key=ops[e.op].key;
    int m=key.find(char(0)),n=key.find(char(0),m+1)-m-1;
    cout<<"E "<<e.op<<" "<<e.to<<" "<<e.d<<" ";
    for(int j=0;j<8;j++)cout<<(j<m?(int)B(key[j]):0);
    cout<<" ";int h=0;
    for(int j=0;j<8;j++){
      int x=j<n?int(B(key[m+1+j]))-10:0;
      if(x<0)h++;
      cout<<abs(x);
    }
    cout<<" "<<h<<" ";
    for(int r=0;r<m;r++)for(int t=0;t<n;t++)
      if(B(key[m+n+2+r])&(1<<t))cout<<r<<t;
    cout<<"\n";
   }
 }
}
