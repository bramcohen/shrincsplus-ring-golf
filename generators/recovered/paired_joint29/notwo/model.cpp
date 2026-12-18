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
R K[6][2][2][3][120000];
void step(R *v,int n,R a,R b){
 if(n==N-1)return;
 v[n+1]=v[n]*b;
 for(int j=n;j>0;j--)v[j]=v[j]*a+v[j-1]*b;
 v[0]*=a;
}
void tables(){
 for(int block=0;block<6;block++)for(int flag=0;flag<2;flag++)for(int mask=0;mask<(flag?16:1);mask+=1<<max(0,4-block))for(int out=0;out<2;out++){
  int n,r;cin>>n>>r;
  int h=2*__builtin_popcount(mask&3),l=2*__builtin_popcount(mask>>2);
  auto &tab=K[block][mask&1][out][mask?2:flag];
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
 for(auto &block:K)for(auto &tab:block[0])for(int i=0;i<120000;i++)
  tab[1][i]=max(0.L,(tab[1][i]-tab[0][i])/2);
 int n;cin>>n;
 while(n--){
  R u;cin>>u; u/=1020;
  R hit[7],b=0;
  for(int i=0;i<7;i++){cin>>hit[i];hit[i]/=1020;if(i)b+=hit[i];}
  R u2=u;
  for(int k=0;k<N;k++,u*=1-hit[0]){
   R x=u;
   for(int z=0;k+z<N;z++,x*=1-b/256){
    R m=x;
    for(int l=0;k+z+l<N;l++,m*=1-b/2048){
     auto &t=tail[k][z][l];t.m+=m;t.s+=m*(1-(hit[2]+hit[5])/2);
    }
   }
  }
  for(int k=0;k<N;k++,u2*=1-hit[0]){
   R x=u2;
   for(int z=0;k+z<N;z++,x*=1-b/512){
    R m=x;
    for(int l=0;k+z+l<N;l++,m*=1-b/2048){
     auto &t=tight[k][z][l];t.m+=m;t.s+=m*(1-(hit[2]+hit[5])/2);
    }
   }
  }
 }
}
using Rates=R[N][N];
Rates rates[36000];
int rank5(int k,int a,int b,int x,int y){
 return C[k+a+b+x+y+4][5]+C[a+b+x+y+3][4]+C[b+x+y+2][3]+C[x+y+1][2]+y;
}
void makeRates(R p,int q){
 for(int y=0;y<=q;y++)for(int z=0;z<=q-y;z++)for(int n=0;n<=q-y-z;n++)for(int m=0;m<=min(2,q-y-z-n);m++){
  auto &dest=rates[ix[y][z][n][m]];
  int r=y+z+n+m;
  if(!r){dest[0][0]=1;continue;}
  auto &src=rates[m?ix[y][z][n][m-1]:n?ix[y][z][n-1][0]:z?ix[y][z-1][0][0]:ix[y-1][0][0][0]];
  R first=m?1.L/512:n?p:z?1.L/2048:0,second=m?1.L/512:n?p:1.L/2048;
  for(int a=0;a<=r;a++)for(int b=0;b<=r-a;b++)dest[a][b]=(a+b<r?src[a][b]:0)+(a?src[a-1][b]*first:0)+(b?src[a][b-1]*second:0);
 }
}

struct State{R v[36000][27];};
State A[2][2];R B[238000][9];
array<R,3> price(int layer,int q){
 const int u=16<<layer;
 fill_n((R*)A,sizeof(A)/sizeof(R),0.L);
 for(int k=0;k<=q;k++)A[0][0].v[ix[k][0][0][0]][0]=C[q][k]*powl(1.L/u,k)*powl(1-1.L/u,q-k);
 for(int j=0;j<11;j++){
  auto &L=K[j==0?0:j==1?1+layer:j<8?4:5];
  R rate=0;
  for(int t=max(7-layer,4*j);t<4*j+4;t++){
   long long D=1LL<<t;
   rate=max(rate,((u*D+2048)/2049-D/2049)/(2.L*D*(u-1)));
  }
  if(j>=3)rate=max(rate,1.L/4096);
  makeRates(rate,q);
  static State next[2][2];
  fill_n((R*)next,sizeof(next)/sizeof(R),0.L);
  for(int e=0;e<2;e++)for(int done=0;done<2;done++){
   fill_n((R*)B,C[q+5][5]*9,0.L);
   for(int k=0;k<=q;k++)for(int x=0;x<=q-k;x++)for(int y=0;y<=q-k-x;y++){
    int l=q-k-x-y;
    for(int z=0;z<=l;z++)for(int tag=0;tag<27;tag++){
     R v=A[e][done].v[ix[k][x][y][z]][tag];if(!v)continue;
     int ty=tag/3%3,tz=tag/9;
     assert((!ty||y)&&(!tz||z));
     int newer=ty==2,marked=newer+(tz==2),dy=ty==1||(ty==2&&y>=2),dz=tz==1||(tz==2&&z>=2);
     auto &w=rates[ix[y-dy-newer][z-(tz==2)-dz][l-z][newer]];
     for(int a=0;a<=l+newer;a++)for(int b=0;b<=l+y-a;b++){
      int rem=min(y,q-k-x-a-b),newtag=tag%3+(rem?3*ty:0);
      auto p=[&](int j,int h){
       if(j<0||h<0)return R(0);
       R cost=w[j][h];
       if(h&&dy)cost+=w[j][h-1]/1024;
       return cost;
      };
      auto one=[&](int j,int h){
       R cost=p(j,h);
       if(dz)cost+=(2*p(j-1,h)+p(j,h-1))/2048;
       return cost;
      };
      R u=one(a,b);
      if(tz==2)u+=(4*one(a-1,b)+one(a,b-1))/2048;
      B[rank5(k,a,b,x,rem)][newtag]+=v*u;
     }
    }
   }
   for(int k=0;k<=q;k++)for(int a=0;a<=q-k;a++)for(int b=0;b<=q-k-a;b++)
   for(int x=0;x<=q-k-a-b;x++)for(int y=0;y<=q-k-a-b-x;y++){
    for(int tag=0;tag<9;tag++){
     R t=B[rank5(k,a,b,x,y)][tag];if(!t)continue;
     for(int out=0;out<2;out++)for(int hit=2*e;hit<3;hit++)
      for(int i=0;i<=k+a+b-(hit>0);i++)next[out][done|(hit==2)].v[ix[i][k+a+b-i][x][y]][3*tag+hit]+=t*L[e][out][hit][ik[k][a][b]+i];
    }
   }
  }
  copy_n((R*)next,sizeof(next)/sizeof(R),(R*)A);
 }
 array<R,3> ans{};
 for(int k=0;k<=q;k++)for(int x=0;x<=q-k;x++)for(int y=0;y<=q-k-x;y++)for(int z=0;z<=q-k-x-y;z++){
  int l=q-k-x-y-z;
  for(int tag=0;tag<27;tag++){
   int marked=tag/9==2, newer=tag/3%3==2, alias=tag/9==1;
   if((newer&&!y)||((marked||alias)&&!z))continue;
   int tracked=alias+marked+(marked&&z>=2);
   auto guard=[&](int slots){
    auto val=tight[k][slots][l];
    if(tracked==1){
     val.m=2*val.m-tight[k][slots-1][l].m;
     val.s=2*val.s-tight[k][slots-1][l].s;
    }
    if(tracked==2){
     val.m=4*val.m-4*tight[k][slots-1][l].m+tight[k][slots-2][l].m;
     val.s=4*val.s-4*tight[k][slots-1][l].s+tight[k][slots-2][l].s;
    }
    return val;
   };
   auto base=guard(z);
   if(newer){
    auto more=guard(z+1);
    base.m=4*more.m-3*base.m;
    base.s=4*more.s-3*base.s;
   }
   int n=ix[k][x][y][z];
   ans[0]+=A[0][0].v[n][tag]*base.m;
   ans[1]+=A[0][1].v[n][tag]*base.m;
   R fee=(4*z*(z-1)+4*z*l+l*(l-1)+(3*marked+alias)*(8*(z-1)+4*l)+(marked&&z>=2?4*(2*(z-2)+8+l):0))/4194304.L;
   for(int d=0;d<2;d++)ans[2]+=A[1][d].v[n][tag]*base.s*fee;
  }
 }
 return ans;
}
int main(){
 int n=0;
 for(int k=0;k<N;k++)for(int x=0;x+k<N;x++)for(int y=0;x+y+k<N;y++)for(int z=0;x+y+z+k<N;z++)ix[k][x][y][z]=n++;
 assert(n<=36000); int pos=0;for(int k=0;k<N;k++)for(int a=0;a+k<N;a++)for(int b=0;b+a+k<N;b++){ik[k][a][b]=pos;pos+=1+k+a+b;} assert(pos<=120000);
 for(int j=0;j<=33;j++){C[j][0]=1;for(int h=1;h<=j;h++)C[j][h]=C[j-1][h-1]+C[j-1][h];}
 tables();
 cout<<setprecision(17);
 int i,q;R scale;

 while(cin>>i>>q>>scale){
  auto a=price(i,q);
  cout<<(16<<i)<<' '<<q;
  for(R t:a)cout<<' '<<t*scale*1e6;
  cout<<endl;
 }
}
