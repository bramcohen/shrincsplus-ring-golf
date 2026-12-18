#include <cstdio>
#include <cstdlib>
#include <array>
#include <algorithm>
#include <vector>
#include <map>
using namespace std;
using Key=array<int,9>;
struct Count{long long n=0; double sum=0;};
int main(int argc,char**argv){
 char h[512];fgets(h,sizeof(h),stdin);
 vector<map<Key,Count>> a(10);
 int n,b,i,k,x,y,z,t;double v;
 while(scanf("%d,%d,%d,%d,%d,%d,%d,%d,%lf",&n,&b,&i,&k,&x,&y,&z,&t,&v)==9){
   if(n==3)continue;
   int m=x+y+z;
   array<Key,10> keys={Key{n,b,i,k,x,y,z,t},Key{n,b,i,k,x,y,z},Key{n,b,i,k,m},Key{n,b,i,k,m,z},Key{n,b,i,k,m,t},Key{n,b,i,k,m,x},Key{n,b,i,k,m,x,y},Key{n,b,i,k,m,x,t},Key{n,b,i,k,m,z,t},Key{n,b,i,k,x,y,z,t&1}};
   for(int p=0;p<10;p++){auto &c=a[p][keys[p]];c.n++;c.sum+=v;}
 }
 for(int j=0;j<10;j++){
  vector<pair<double,Key>> w;
  long long N=0;
  for(auto const& [k,c]:a[j]){w.emplace_back(c.sum/c.n,k);N+=c.n;}
  sort(w.begin(),w.end());
  printf("%d groups %zu",j,w.size());
  auto it=w.begin();double spent=0;
  for(int lim:{10,25,50,75,100,150,200}){
   while(it!=w.end()&&spent+a[j][it->second].sum<=lim){
     auto c=a[j][it++->second];spent+=c.sum;N-=c.n;
   }
   printf(" %lld",N);
  }
  puts("");
 }
}
