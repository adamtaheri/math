struct Sig{
   u16 s[11]={};
   bool operator==(const Sig&b)const{return memcmp(s,b.s,sizeof(s))==0;}
};
struct Hash{
   size_t operator()(const Sig&a) const{
      u64 h=1; for(u16 x:a.s){if(!x)break;h=h*172551+x;}return h;
   }
};
unordered_map<Sig,u64,Hash> profiles;
// A bit code for a nonempty set of disjoint new moves on five labels.
int bits5[32][32],nb5;
unordered_map<Sig,u64,Hash> extensions;
void makebits(){
 for(int a=1;a<32;a++)if(pc(a)>=2){
    bits5[a][0]=bits5[0][a]=++nb5;
    for(int b=1;b<a;b++)if(pc(b)>=2&&!(a&b))bits5[a][b]=bits5[b][a]=++nb5;
 }
 assert(nb5==51);
}
struct Hist{
 int token[5], seen[5], n, sup[10], incidence[10];
 int h[32];
};
long long nhist;
int count5;
void explore(const Hist &v){
 nhist++;
 int val=v.h[31];
 int cost[32]={};for(int j=0;j<v.n;j++)cost[v.sup[j]]+=v.incidence[j];
 Sig sig;int m=0;for(int j=1;j<32;j++)if(cost[j])sig.s[m++]=j*64+cost[j];
 u64 &e=profiles[sig];
 e=max<u64>(e&31,val)|(e&~31ull);
 if(v.n)e|=1ull<<(v.sup[v.n-1]+5);
 count5=max(count5,val);
 if(v.n==10)return;
 int feasible[32],nfeasible=0; u64 bits=0;
 for(int x=3;x<32;x++)if(pc(x)>1){
    int b[5],k=0;for(int r=x;r;r&=r-1)b[k++]=__builtin_ctz(r);
    bool once=0;do{
       Hist u=v;bool ok=1;
       for(int j=0;j<k;j++){
           int z=b[j],token=v.token[b[(j+1)%k]];
           if(v.seen[z]&token){ok=0;break;}
           u.token[z]=token;u.seen[z]|=token;
       }
       if(!ok)continue;
       if(!once){
         once=1;
         bits|=1ull<<bits5[x][0];
         for(int j=0;j<nfeasible;j++)if(!(feasible[j]&x))bits|=1ull<<bits5[x][feasible[j]];
         feasible[nfeasible++]=x;
       }
       for(int j=0;j<u.n;j++)if(x&u.sup[j])u.sup[j]|=x;
       u.sup[u.n]=x;u.incidence[u.n]=k;u.n++;
       for(int j=0;j<32;j++)u.h[j]=v.h[j&~x]+((x&~j)?0:v.h[j]);
       explore(u);
    }while(next_permutation(b+1,b+k));
 }
 extensions[sig]|=bits;
}
void init5(){
 makebits();Hist v={};fill(v.h,v.h+32,1);for(int i=0;i<5;i++)v.seen[i]=v.token[i]=1<<i;
 explore(v);assert(nhist==7011835&&count5==16);
 fprintf(stderr,"small5 n=%lld signatures=%zu max=%d at %.3f\n",nhist,profiles.size(),count5,clock()*1./CLOCKS_PER_SEC);
}
