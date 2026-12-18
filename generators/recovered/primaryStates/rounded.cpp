// Generate rounded integer prefix masses. Outputs are checked again against the Lean recurrence.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using Z = unsigned __int128;
constexpr Z radix = Z(1) << 80;
constexpr uint64_t base = 201ULL << 24;
struct Edge {int l; uint64_t value;};
struct Sum {int x; Z value;};
Z add(Z a, Z b){assert(a+b>=b);return a+b;}
Z times(Z a,uint64_t b){assert(!b||a<=(~Z(0))/b);return a*b;}
void emit(Z x){if(x>=10)emit(x/10);putchar('0'+(int)(x%10));}
void run(int g,int gap){
 vector<vector<Edge>> incoming(2048);
 for(int j=0;j<11;j++)for(int k=0;k<=1<<j;k++){
   int u=1024>>j,b=(2*k+1)*u,f=min(k,1024-k);
   if(b>=2048)continue;
   int edge=j<10&&k==0?max(u,48):u;
   uint64_t num=base*edge/(134*u);
   assert(num*(134*u)==base*edge);
   if(j==10&&f<512){
     int div=max(24,2<<(f?32-__builtin_clz(f):0));
     assert(base%div==0);
     num+=base/div;
   }
   num*=2*u+4*min(2*u,3*g+2);
   assert(num%(2*u)==0);
   incoming[b].push_back({max(0,(2*k-1)*u),num/(2*u)});
 }
 vector<vector<Sum>> prefix(2048);
 vector<Z> endpoints(2048);
 endpoints[0]=radix;
 for(int b=1;b<2048;b++){
   vector<Z> raw(b);
   for(auto a:incoming[b]){
     for(int r=max(0,a.l-gap);r<b;r++){
       Z v=radix;
       if(r){
         auto &P=prefix[r];
         auto it=lower_bound(P.begin(),P.end(),a.l-gap,[](Sum x,int y){return x.x<y;});
         if(it==P.begin())continue;
         v=prev(it)->value;
       }
       raw[r]=add(raw[r],times(v,a.value));
     }
   }
   Z running=0;
   for(int r=0;r<b;r++)if(raw[r]){
      running=add(running,raw[r]);
      endpoints[b]=add(running,base-1)/base;
      prefix[b].push_back({r,endpoints[b]});
   }
 }
 printf("%d %d",g,gap);
 for(auto x:endpoints){putchar(' ');emit(x);}
 putchar('\n');
}
int main(){for(int g=1;g<=28;g++){run(g,g-1);run(g,g);}}
