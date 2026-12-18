#include <cfenv>
#pragma STDC FENV_ACCESS ON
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

R shortK[6][4][2][N][N][N],pre[44];
void initShort(){
 int id,c,mask,n,r;
 while(cin>>id&&id>=0){
  cin>>c>>mask>>n>>r;
  int m=__builtin_popcount(mask),h=2*__builtin_popcount(mask&3),l=2*m-h;
  while(n--){
   R one,two,a,b,d,e,f,g;cin>>one>>two>>a>>b>>d>>e>>f>>g;
   one/=r;if(mask)one/=4;
   a=(a+b)/(16*r); d=(d+e)/(16*r); f=(f+g)/(16*r);
   for(int j=0;j<m;j++){R z,w;cin>>z>>w;one*=(z+w)/(4*r);}
   for(int k=0;k+h+l<N;k++,one*=a){
    R b0=one;
    for(int i=h;i+k+l<N;i++,b0*=d){
     R t=b0;for(int j=0;j<h;j++)t*=i-j;
     for(int o=l;o+i+k<N;o++,t*=f){
      R u=t;for(int j=0;j<l;j++)u*=o-j;
      shortK[id][c][mask&1][k][i][o]+=u;
     }
    }
   }
  }
 }
}

R extra[44][80][4][2];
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
 data(false);initShort();
 static_assert(sizeof(R)==8);
 assert(fegetround()==FE_TONEAREST);
 assert(!fesetround(FE_UPWARD));feclearexcept(FE_ALL_EXCEPT);
 cout<<hexfloat;
 for(auto &a:K)for(auto &b:a)for(auto &c:b)for(auto &dd:c)for(auto &x:dd)x*=1.L+0x1p-17L;
 for(auto &a:shortK)for(auto &b:a)for(auto &c:b)for(auto &dd:c)for(auto &e:dd)for(auto &x:e)x=max(0.L,x)*(1.L+0x1p-26L);
 
 for(int n=0;n<T;n++){
  choose[n][0]=1;
  for(int k=1;k<=n;k++)choose[n][k]=choose[n-1][k-1]+choose[n-1][k];
 }
 for(int id:{1623,3223,6423,1607,3207,6407,1608,3208,6408,1609,3209,6409,1610,3210,6410,1611,3211,6411,1612,3212,6412,1613,3213,6413,1614,3214,6414,1615,3215,6415,1616,3216,6416,1617,3217,6417,1618,3218,6418,1619,3219,6419,1620,3220,6420,1621,3221,6421,1622,3222,6422,1624,3224,6424,1625,3225,6425,1626,3226,6426,1627,3227,6427,1628,3228,6428}){
  int layer=id<3200?0:id<6400?1:2, q=id%100;
  const R eps=0;
  int u=16<<layer;if(argc>=2&&atoi(argv[1])!=u)continue;if(argc>=3&&atoi(argv[2])!=q)continue;
  fill_n((R*)extra,sizeof(extra)/sizeof(R),0.L);Grid A,B,backup;R tailcost[3]={};
  R skip=0;
  for(int k=0;k<=q;k++){
   R p=choose[q][k]*pwr(1.L/u,k)*pwr(1-1.L/u,q-k);
   if(k<=28) A[k<<22]=p;
  }
  for(int j=0;j<10;j++){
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
    assert(k+x+y+z<=q); int both=z+y-ny+n;
    R E=(y+z-ny+3*m)/2048.L+n*rate,D=E+ny/2048.L;
    R omitted=v;
    for(int r=0;r<=q-k-x;r++){
     if(r+k>=N||omitted<eps){skip+=min(v,omitted);break;}
     int rem=min(y,q-k-x-r),newtag=2*((tag&1)|(rem?(tag&2):0));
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
      if(j>=0)for(int c=0;c<4;c++){
       int recent=min(q,k+r+x+y+(c<2?z:0));
       int high=min(recent,int(k+r>0)+(tag&1)+(tag>>1&1));
       int mid=min(recent-high,int(c==0&&(tag&4)));
       extra[4*j+c][recent][high][mid]+=w*max(0.L,shortK[j==0?0:j==1?1+layer:j<8?4:5][c][e][k][a][b]);
      }
      if(j==9)continue;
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
   if(j==9)cerr<<u<<" "<<q<<" "<<j<<" states "<<A.size()<<" skip "<<skip<<endl;
  }

  for(int j=0;j<40;j++){
   R D[80]={};
   for(int recent=0;recent<=q;recent++)for(int high=0;high<=3;high++)for(int mid=0;mid<=1;mid++){
    R mass=extra[j][recent][high][mid];if(!mass)continue;
    assert(recent>=high+mid);if(j==32||j==33)cout<<"R "<<j<<" "<<recent<<" "<<high<<" "<<mid<<" "<<mass<<endl; R p[80]={1};
    for(int i=0;i<q;++i){
     R r=i<high?8:i<high+mid?4:i<recent?2:1;
     for(int h=i+1;h>=1;h--)p[h]+=p[h-1]*h*r/2048;
    }
    for(int h=0;h<=q;h++)D[h]+=p[h]*mass;
   }
   assert(!fetestexcept(FE_DIVBYZERO|FE_OVERFLOW|FE_INVALID|FE_UNDERFLOW));cout<<u<<" "<<q<<" "<<j+1;
   for(int h=0;h<=q;h++)cout<<" "<<D[h];
   cout<<endl;
  }
 }
}
