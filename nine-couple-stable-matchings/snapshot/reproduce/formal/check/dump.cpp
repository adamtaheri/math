// Export exact support, margins and the table actually used by rn.hpp.
#include "model.hpp"
#include "rn.hpp"
int main(){
 load();precalc();
 for(size_t z=0;z<ops.size();++z){
    auto& key=ops[z].key;
    int n=key.find(char(0)),m=key.find(char(0),n+1)-n-1;
    assert(n>0&&m>0&&n<=8&&m<=8);
    int source[9]={},ptr=0;
    for(int i=0;i<8;++i){
       int a=i<n?key[i]:0; cout<<a;
       for(int j=0;j<a;++j)source[ptr++]=i;
    }
    assert(ptr==9);cout<<" ";
    for(int j=0;j<8;++j)cout<<(j<m?abs(key[n+1+j]-10):0);
    cout<<" ";
    vector<pair<int,int>> slots;
    for(int i=0;i<n;++i)for(int j=0;j<m;++j)
       if(unsigned(B(key[n+m+2+i]))>>j&1){cout<<i<<j;slots.emplace_back(i,j);}
    for(auto&a:wire[z]){
       int val[8][8]={},seen=0;
       int last[8]={};
       for(int j=0;j<m;j++){
          assert(a.r[j+1]-a.r[j]==abs(key[n+1+j]-10));
          for(int k=a.r[j];k<a.r[j+1];k++){
             int p=a.seq[k];assert(p<9);int i=source[p];assert(p+1>last[i]);last[i]=p+1;
             assert(B(key[n+m+2+i])>>j&1);
             ++val[i][j];seen|=1<<p;
          }
       }
       assert(seen==511);cout<<" ";
       for(auto [i,j]:slots){assert(val[i][j]>0);cout<<val[i][j];}
    }
    cout<<"\n";
 }
 assert(cout.good());
}
