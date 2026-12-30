// Convert independent per-job Zstandard frames to flat little-endian records.
// Checks only transport and sizes. The Lean program checks the traversal shape.
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <zstd.h>
using namespace std;
int main(int argc,char**argv){
 assert(argc==2);ifstream f(argv[1],ios::binary);
 uint32_t h[5];assert(f.read((char*)h,20));
 assert(h[0]==0x4a394d31u&&h[2]==421&&h[3]==15&&h[4]<=250000);
 cout.write((char*)h,20);
 vector<uint32_t> out;vector<char> z;
 for(unsigned i=0;i<=h[4];i++){
   uint32_t a[3];assert(f.read((char*)a,12));
   assert(a[0]&&a[1]<=a[0]&&a[0]<=150000000&&a[2]<=200000000);
   z.resize(a[2]);out.resize(a[0]);
   assert(f.read(z.data(),a[2]));
   assert(ZSTD_decompress(out.data(),out.size()*4,z.data(),z.size())==out.size()*4);
   cout.write((char*)a,8);cout.write((char*)out.data(),out.size()*4);
 }
 cout.flush();assert(cout.good()&&f.peek()==EOF&&!f.bad());
}
