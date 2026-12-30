// Short tags are represented by one byte. 255 is followed by a 32-bit value.
// Decompressing then recompressing per record at level 2 restores the raw proof.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
#include <cassert>
#include <zstd.h>
using namespace std;
int main(int argc,char**argv){
 assert(argc==2);
 bool encode=atoi(argv[1])!=0;
 uint32_t h[5];assert(fread(h,4,5,stdin)==5&&h[0]==0x4a394d31u&&h[4]<=250000);
 assert(fwrite(h,4,5,stdout)==5);
 vector<uint32_t> a;
 vector<unsigned char> z;
 for(unsigned j=0;j<=h[4];j++){
    uint32_t b[3];assert(fread(b,4,2,stdin)==2&&b[0]>0&&b[0]<=150000000);
    assert(fwrite(b,4,2,stdout)==2);a.resize(b[0]);
    if(encode){
       assert(fread(a.data(),4,a.size(),stdin)==a.size());
       for(auto v:a){ putchar_unlocked(v>=255?255:v); if(v>=255)assert(fwrite(&v,4,1,stdout)==1); }
    }else{
       for(auto&v:a){
         auto c=getchar_unlocked();assert(c!=EOF);if(c==255){assert(fread(&v,4,1,stdin)==1&&v>=255);}else v=c;
       }
       z.resize(ZSTD_compressBound(4*a.size()));
       auto k=ZSTD_compress(z.data(),z.size(),a.data(),a.size()*4,2);
       assert(!ZSTD_isError(k)&&k<UINT32_MAX);
       uint32_t m=k;
       assert(fwrite(&m,4,1,stdout)==1&&fwrite(z.data(),1,k,stdout)==k);
    }
 }
 assert(getchar()==EOF&&feof(stdin)&&!ferror(stdin)&&!fflush(stdout)&&!ferror(stdout));
}
