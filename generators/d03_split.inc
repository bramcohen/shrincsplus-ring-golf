#include <array>
#include <iostream>
#include <cassert>
#include <cmath>
#include <algorithm>
#include <iomanip>
using namespace std;
using R=long double;
constexpr int N=29;
struct Cell { R m=0,s=0; };
Cell tail[N][N][N],tight[N][N][N];
int ix[N][N][N][N],ik[N][N][N],C[34][34];
R K[6][2][2][2][120000];
void step(R *v,int n,R a,R b){
 if(n==N-1)return;
 v[n+1]=v[n]*b;
 for(int j=n;j>0;j--)v[j]=v[j]*a+v[j-1]*b;
 v[0]*=a;
}
void tables(){
 for(int block=0;block<6;block++)for(int mask=0;mask<16;mask+=1<<max(0,4-block))for(int out=0;out<2;out++){
  int n,r;cin>>n>>r;
  int h=2*__builtin_popcount(mask&3),l=2*__builtin_popcount(mask>>2);
  auto &tab=K[block][mask&1][out][!!mask];
  while(n--){
   R one,two,a,b,c,d,e,f;cin>>one>>two>>a>>b>>c>>d>>e>>f;
   one/=r;two/=r*r;a/=16*r;b/=16*r;c/=16*r;d/=16*r;e/=16*r;f/=16*r;
   if(mask)one/=4;
   R A[N]={1};
   int m=0;
   for(int j=0;j<4;j++)if(mask>>j&1){
    R drop,keep;cin>>drop>>keep;
    step(A,m++,drop/(4*r),keep/(4*r));
   }
   for(int k=0;k+h+l<N;k++){
    R B[N];copy(A,A+k+m+1,B);
    for(int j=h;j+k+l<N;j++){
     if(j>h&&!(c||d))break;
     R D[N];copy(B,B+k+m+j-h+1,D);
     for(int t=l;t+j+k<N;t++){
      if(t>l&&!(e||f))break;
      R w=one;
      for(int g=0;g<h;g++)w*=j-g;
      for(int g=0;g<l;g++)w*=t-g;
      int limit=k+j+t-m;
      R *p=tab+ik[k][j][t];
      for(int i=0;i<=limit;i++)p[i]+=w*D[i];
      step(D,limit,e,f);
     }
     step(B,k+m+j-h,c,d);
    }
    step(A,k+m,a,b);
   }
  }
 }
 for(int b=0;b<6;b++)for(auto &j:K[b])for(auto &p:j)for(auto &t:p)for(auto &v:t)v=max(0.L,v);
