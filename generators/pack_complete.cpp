// Minimal zero-gap covers, by fresh degree k, alias count c, and marked degree r.
#include <map>
#include <vector>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <algorithm>
using namespace std;
struct Poly { double v[3][78][78]={}; };
struct Arc{int a,b,j,alias;};
int main(int argc,char**argv){
 constexpr int N=2048;
 cout<<setprecision(17);
 vector<vector<Arc>> moves(N);
 for(int j=argc>1?atoi(argv[1]):0;j<11;j++)for(int x=0;x<=1<<j;x++){
  int w=1024>>j,d=min(x,1024-x);
  int a=max(0,(2*x-1)*w),b=min(N,(2*x+1)*w);
  int v=j<10||d>=512?0:1024>>(1+(d?32-__builtin_clz(d):0));
  for(int i=a;i<b;i++)moves[i].push_back({a,b,j,v});
 }
 for(int t=15;t<=26;t++)for(double e:{.5,.75,.875,1.}){
  vector<map<int,Poly>> dp(N+1);
  dp[0][-1].v[0][0][0]=1;
  for(int i=0;i<N;i++){
   Poly sum;
   auto it=dp[i].begin();
   sort(moves[i].begin(),moves[i].end(),[](Arc x,Arc y){return x.a<y.a;});
   for(auto [a,b,j,v]:moves[i]){
    while(it!=dp[i].end()&&it->first<a){
     for(int c=0;c<=2;c++)for(int k=0;k<=77;k++)for(int r=0;r<=k+c&&r<=77;r++)
      sum.v[c][k][r]+=it->second.v[c][k][r];
     ++it;
    }
    if(it==dp[i].begin())continue;
    auto &to=dp[b][i];
    double x=pow((1<<max(0,t+j-25))-1,e);
    for(int c=0;c<=2;c++)for(int k=0;k<=77;k++)for(int r=0;r<=k+c&&r<=77;r++){
     double y=sum.v[c][k][r];
     if(k<77){to.v[c][k+1][r]+=y;if(r<77)to.v[c][k+1][r+1]+=y*x;}
     if(v&&c<2){to.v[c+1][k][r]+=y*v;if(r<77)to.v[c+1][k][r+1]+=y*v*x;}
    }
   }
   dp[i].clear();
  }
  for(int c=0;c<=2;c++)for(int k=1;k<=77;k++)if(k+c>=3){
   cout<<t<<' '<<e<<' '<<c<<' '<<k;
   for(int r=0;r<=k;r++){double y=0;for(auto &p:dp[N])y+=p.second.v[c][k][r];cout<<' '<<y;}
   cout<<'\n';
  }
 }
}
