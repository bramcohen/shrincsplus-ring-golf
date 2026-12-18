#include <array>
#include <iostream>
#include <cassert>
#include <cmath>
#include <algorithm>
#include <iomanip>
using namespace std;
using R=long double;
constexpr int N=29,T=99;
struct Cell { R m=0,s=0; };
Cell center[T][T][T],tail[T][T][T],tight[T][T][T];
int ix[N][N][N][N],ik[N][N][N],C[34][34];
R K[9][2][2][2][120000];
void step(R *v,int n,R a,R b){
 if(n==N-1)return;
 v[n+1]=v[n]*b;
 for(int j=n;j>0;j--)v[j]=v[j]*a+v[j-1]*b;
 v[0]*=a;
}
void tables(){
 for(int block=0;block<9;block++)for(int mask=0;mask<16;mask+=1<<max(0,4-block))for(int out=0;out<2;out++){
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
 for(int b=0;b<9;b++)for(auto &j:K[b])for(auto &p:j)for(auto &t:p)for(auto &v:t)v=max(0.L,v);
 int n;cin>>n;
 while(n--){
  R u;cin>>u; u/=1020;
  R hit[7],b=0;
  for(int i=0;i<7;i++){cin>>hit[i];hit[i]/=1020;if(i)b+=hit[i];}
  R u2=u;
  R h=u;
  for(int k=0;k<T;k++,h*=1-hit[0]){
   R x=h;
   for(int z=0;k+z<T;z++,x*=1-(b+hit[0])/256){
    R m=x;
    for(int l=0;k+z+l<T;l++,m*=1-(b+hit[0])/2048){
     auto &t=center[k][z][l];t.m+=m;t.s+=m*(1-hit[0]);
    }
   }
  }
  for(int k=0;k<T;k++,u*=1-hit[0]){
   R x=u;
   for(int z=0;k+z<T;z++,x*=1-b/256){
    R m=x;
    for(int l=0;k+z+l<T;l++,m*=1-b/2048){
     auto &t=tail[k][z][l];t.m+=m;t.s+=m*(1-(hit[2]+hit[5])/2);
    }
   }
  }
  for(int k=0;k<T;k++,u2*=1-hit[0]){
   R x=u2;
   for(int z=0;k+z<T;z++,x*=1-b/512){
    R m=x;
    for(int l=0;k+z+l<T;l++,m*=1-b/2048){
     auto &t=tight[k][z][l];t.m+=m;t.s+=m*(1-(hit[2]+hit[5])/2);
    }
   }
  }
 }
}

#include <cstdio>
void setup(){
 int pos=0;
 for(int k=0;k<N;k++)for(int a=0;a+k<N;a++)for(int b=0;a+b+k<N;b++){
  ik[k][a][b]=pos;pos+=1+k+a+b;
 }
 assert(pos<=120000);
}
template<class P> void io(P& p,FILE *f,bool save){
 if(save){assert(fwrite(&p,sizeof p,1,f)==1);}
 else {assert(fread(&p,sizeof p,1,f)==1);}
}
void data(bool save){
 setup();if(save)tables();
 auto f=fopen("high.cache",save?"wb":"rb");assert(f);
 io(K,f,save);io(center,f,save);io(tail,f,save);io(tight,f,save);fclose(f);
}
#include <unordered_map>
#include <vector>
#include "fees.h"
R memo[3][80][29][3][29];
R forced(int t,int n,int r,int m,int x){
 r=min(n,r);m=min(r,m);
 auto &cached=memo[t][n][r][m][x];
 if(cached)return cached;
 R a[33]={1};
 auto add=[&](int p){for(int i=32;i>0;i--)a[i]+=a[i-1]*p/2048;};
 for(int i=0;i<n;i++)add(i<m?8:i<r?2:1);
 R fee=a[3]*F[t][3];
 for(int i=0;i<x;i++)add(i==0?8:2);
 for(int i=4;i<=32;i++)fee+=a[i]*F[t][i];
 return cached=fee;
}
using Grid=unordered_map<uint32_t,R>;

R choose[T][T];
R pwr(R x,int n){R a=1;while(n){if(n&1)a*=x;x*=x;n>>=1;}return a;}
int main(int argc,char **argv){
 data(false);cout<<setprecision(15);
 for(int n=0;n<T;n++){
  choose[n][0]=1;
  for(int k=1;k<=n;k++)choose[n][k]=choose[n-1][k-1]+choose[n-1][k];
 }
 for(int id:{1629,1630,1631,1632,1634,1637,1644,1652,1660,1668,3229,3230,3231,3232,3233,3234,3235,3237,3240,3246,3272,6429,6430,6431,6432,6433,6434,6436,6438,6442,6452,6477}){
  int layer=id<3200?0:id<6400?1:2, q=id%100;
  const R eps=ldexp(1.L,-140+max(0,(q-30)/3)-2*layer);
  int u=16<<layer;if(argc>=2&&atoi(argv[1])!=u)continue;if(argc>=3&&atoi(argv[2])!=q)continue;
  Grid A,B,backup;R tailcost[3]={};
  R skip=0;
  for(int k=0;k<=q;k++){
   R p=choose[q][k]*pwr(1.L/u,k)*pwr(1-1.L/u,q-k);
   if(k<=28) A[k<<22]=p;
  }
  for(int j=0;j<14;j++){
   int slot=min(j,10);
   if(j==10)backup=A;
   if(j>10)A=backup;
   auto &L=K[j==0?0:j==1?1+layer:j<8?4:j<10||j==13?5:j-4];
   R rate=0;
   for(int t=max(7-layer,4*slot);t<4*slot+4;t++){
    long long M=1LL<<t;
    rate=max(rate,((u*M+2048)/2049-M/2049)/(2.L*M*(u-1)));
   }
   if(j>=3)rate=max(rate,1.L/4096);
   B.clear();
   for(auto [h,v]:A){
    int k=h>>22,x=h>>16&63,y=h>>10&63,z=h>>4&63,tag=h>>1&7,e=h&1;
    int n=q-k-x-y-z, m=__builtin_popcount(tag>>1),ny=tag&2?0:y;
    int both=z+y-ny+n;
    R E=(y+z-ny+3*m)/2048.L+n*rate,D=E+ny/2048.L;
    R omitted=v;
    for(int r=0;r<=28-k-x;r++){
     if(r+k>=N||omitted<eps){skip+=min(v,omitted);break;}
     int rem=min(y,28-k-x-r),newtag=2*((tag&1)|(rem?(tag&2):0));
     int base=((k+r)<<16)+(x<<10)+(rem<<4)+(newtag<<1);
     // Maclaurin applied to the labels eligible on both halves.
     R top[N]={};top[0]=v;
     for(int t=1;t<=min(both,r);t++)top[t]=top[t-1]*E*(both-t+1)/(both*t);
     R early[N]={};
     for(int b=0;b<=min(ny,r);b++){
      R w=top[r-b]*choose[ny][b]*ldexp(1.L,-11*b);
      for(int a=0;a<=r-b;a++)early[a]+=w*choose[r-b][a];
     }
     for(int a=0;a<=min(r,both);a++){
      R w=early[a];if(!w)continue;
      int b=r-a,idx=ik[k][a][b];
      for(int out=0;out<2;out++)for(int hit=e;hit<2;hit++){
       if(hit&&a<2&&b<2)continue;
       R *ker=L[e][out][hit]+idx;
       R use=w;
       if(j>=10&&j<13)use*=forced(j-10,q-k-x-r,y+z,m,tag&1?x:0);
       for(int i=0;i<=k+r;i++){
        R inc=use*ker[i];if(inc>eps)B[base+(i*((1<<22)-(1<<16)))+out+2*hit]+=inc;
        else skip+=inc;
       }
      }
     }
     omitted*=16*(E+D)/(r+1);
    }
   }
   if(j>=10&&j<13)for(auto [h,v]:B){
    int k=h>>22,x=h>>16&63,y=h>>10&63,z=h>>4&63,tag=h>>1&7,e=h&1;
    if(!e)continue;
    int newer=tag>>1&1,l=q-k-x-y-z;
    auto gd=center[k][z+newer*y][l];
    if(newer){gd.m=2*gd.m-center[k][z+y-1][l].m;gd.s=2*gd.s-center[k][z+y-1][l].s;}
    tailcost[j-10]+=v*(gd.m+(gd.s-gd.m)/(1<<(13-j)));
   }
   swap(A,B);
   if(argc>3)cerr<<j<<" states "<<A.size()<<" skip "<<skip<<endl;
  }
  R out=0,last=0,deep=0;
  for(auto [h,v]:A){
   int k=h>>22,x=h>>16&63,y=h>>10&63,z=h>>4&63,tag=h>>1&7,e=h&1;
   int l=q-k-x-y-z,marked=tag>>2,newer=(tag>>1)&1;
   auto base=(newer||marked)?tail[k][z+newer*y][l]:tight[k][z][l];
   if(newer){
    base.m=2*base.m-tail[k][z+y-1][l].m;
    base.s=2*base.s-tail[k][z+y-1][l].s;
   }
   R fee=(4*z*(z-1)+4*z*l+l*(l-1)+marked*(24*(z-1)+12*l))/4194304.L;
   if(e){
    last+=v*base.s*fee;
    R A=2*z+6*marked+l,B=4*z+l+8*newer*y;
    R AB=8*z+24*marked+l,ABB=4*(AB-l)+l;
    R BB=16*z+l+64*newer*y,BBB=64*z+l+512*newer*y;
    R trip=(3*(A*(B*B-BB)-2*(AB*B-ABB))+2*(B*B*B-3*B*BB+2*BBB))/8589934592.L;
    assert(trip>=0);
    deep+=v*base.s*trip;
   }else out+=v*base.m;
  }
  cout<<u<<' '<<q<<' '<<-log2l(out+last+skip)<<' '<<out<<' '<<last<<' '<<skip<<' '<<deep<<' '<<tailcost[0]<<' '<<tailcost[1]<<' '<<tailcost[2]<<endl;
 }
}
