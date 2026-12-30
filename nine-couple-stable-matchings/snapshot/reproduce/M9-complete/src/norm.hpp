// Normalized matrices with omitted diagonal. b bit (9i+j) is set if the man
// at i has already met the woman currently at j (i != j).
using Mat=unsigned __int128;
struct Pair { Mat b,r; };
constexpr Mat diag=[](){ Mat x=0; for(int i=0;i<9;i++)x|=Mat(1)<<(10*i);return x;}();
constexpr Mat col=[](){ Mat x=0; for(int i=0;i<9;i++)x|=Mat(1)<<(9*i);return x;}();
constexpr Mat row=511;
inline uint64_t mix64(uint64_t x){x^=x>>29;x*=0x9e3779b97f4a7c15ULL;return x^(x>>29);}
thread_local vector<Pair> ways[37];
thread_local LL work[73],mx[73],gen[73];
struct Entry { Mat m;unsigned mark; };
thread_local Entry table[1<<14];
thread_local unsigned tick;
void seed(){ways[0].push_back({0,0});}
inline void push(vector<Pair>& a,Mat x,Mat y){
 if(x>y)swap(x,y);
 auto &e=table[mix64((uint64_t)x+(uint64_t)(x>>59)*1153)&16383];
 if(e.mark==tick&&e.m==x)return;
 e={x,tick};a.push_back({x,y});
}
inline Mat exchange(Mat x,Mat mask,int d){
 Mat w=(x^(x>>d))&mask;return x^w^(w<<d);
}
void swapOnly(int i){
 int l=steps[i].port[0],r=steps[i].port[1];
 if(l>r)swap(l,r);
 int d=r-l;
 Mat newbits=(Mat(1)<<(9*l+r))|(Mat(1)<<(9*r+l)),rowA=row<<(9*l),colA=col<<l;
 auto& out=ways[i+1];
 for(auto [x,y]:ways[i]){
   if(x&newbits)continue;
   // (incoming matrix conjugate under side swap is its transpose).
   push(out,exchange(x,rowA,9*d)|newbits,exchange(y,colA,d)|newbits);
   if(x!=y)push(out,exchange(x,colA,d)|newbits,exchange(y,rowA,9*d)|newbits);
 }
}
inline Mat permuteRows(Mat x,int k,const int *a,const int *b){
 Mat z=x;
 for(int i=0;i<k;i++)z=(z&~(row<<(a[i]*9)))|(((x>>(b[i]*9))&row)<<(a[i]*9));
 return z;
}
inline Mat permuteCols(Mat x,int k,const int *a,const int *b){
 Mat z=x;
 for(int i=0;i<k;i++)z=(z&~(col<<a[i]))|(((x>>b[i])&col)<<a[i]);
 return z;
}
void larger(int i){
 auto &s=steps[i];int k=s.k;auto&out=ways[i+1];
 for(auto [x,y]:ways[i]){
   bool fresh[9]={};int p[9],q[9],d[9],u[9],v[9];
   for(int j=0;j<k;j++)fresh[j]=!(((x|y)>>(9*s.port[j]))&row);
   iota(p,p+k,0);
   do{
     bool ok=true;
     for(int j=0;j<k;j++){
       int a=p[j],b=p[(j+1)%k];d[a]=s.port[b];
       if((x>>(s.port[a]*9+d[a]))&1){ok=false;break;}
     }
     if(!ok)continue;
     iota(q,q+k,0);
     do{
       int prev=-1;bool use=true;
       for(int a=0;a<k;a++){
          int b=q[a];
          if(fresh[b]){if(prev>b){use=false;break;}prev=b;}
          u[a]=s.port[b];v[a]=d[b];
       }
       if(use)push(out,permuteCols(permuteRows(x|diag,k,s.port,u),k,s.port,v)&~diag,
                       permuteCols(permuteRows(y|diag,k,s.port,v),k,s.port,u)&~diag);
     }while(next_permutation(q,q+k));
   }while(next_permutation(p+1,p+k));
 }
}
bool extend(int i,int t){
 for(;i<msteps;i++){
   auto& out=ways[i+1];out.clear();if(!++tick){for(auto &e:table)e.mark=0;++tick;}
   work[t]+=ways[i].size();
   if(steps[i].k==2)swapOnly(i);else larger(i);
   if(out.empty())return false;
   gen[t]+=out.size();
   mx[t]=max(mx[t],(LL)out.size());
 }
 return true;
}
