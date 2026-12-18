#include <array>
#include <iostream>
#include <cassert>
#include <cmath>
#include <algorithm>
#include <iomanip>
using namespace std;
using R=long double;
constexpr int N=38,T=99;
struct Cell { R m=0,s=0; };
Cell center[T][T][T],tail[T][T][T],tight[T][T][T];
int ix[N][N][N][N],ik[N][N][N],C[40][40];
R K[13][2][2][2][340000];
void step(R *v,int n,R a,R b){
 if(n==N-1)return;
 v[n+1]=v[n]*b;
 for(int j=n;j>0;j--)v[j]=v[j]*a+v[j-1]*b;
 v[0]*=a;
}
void tables(){
 for(int block=0;block<13;block++)for(int mask=0;mask<16;mask+=1<<max(0,4-block))for(int out=0;out<2;out++){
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
 for(int b=0;b<13;b++)for(auto &j:K[b])for(auto &p:j)for(auto &t:p)for(auto &v:t)v=max(0.L,v);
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
 assert(pos<=340000);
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
#include "hits.h"
R partialK[2][2][2][340000];
R preK[2][2][2][340000];void partial(){
 for(int block=0;block<1;block++)for(int mask=0;mask<16;mask+=1)for(int out=0;out<2;out++){
  int n,r;cin>>n>>r;
  int h=2*__builtin_popcount(mask&3),l=2*__builtin_popcount(mask>>2);
  auto &tab=partialK[mask&1][out][!!mask];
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
 for(int b=0;b<1;b++)for(auto &j:partialK)for(auto &p:j)for(auto &t:p)for(auto &v:t)v=max(0.L,v);
}
int target,band,unit; R totalJ[]={0,0,0,6,13,28,57,116}, weightedJ[]={0,0,0,8,17,36,73,148};R F32[]={0,0,0,18,192,3240,60480,1471680}; R grant32[340000];
R rho,marker;
R memo[3][99][38][3][38];
R second[4],secondary,failed[3];
Cell gd2[38][38][99];
void guards(){
 fill_n((R*)gd2,sizeof(gd2)/sizeof(R),0.L);
 for(auto &g:hits){
  R h=g[0]/1020.L,b=g[1]/1020.L,w=g[2]/1020.L;
  R z0=w*powl(1-rho*b,band+5);
  for(int k=0;k<=37;k++,z0*=1-h){
   R y=z0;
   for(int z=0;z+k<=37;z++,y*=1-b/256){
    R r=y;
    for(int l=0;l+k+z<=98;l++,r*=1-b/2048){
     auto &cell=gd2[k][z][l];cell.m+=r;cell.s+=r*(1-h);
    }
   }
  }
 }
}
void compute(int q){
 R a[91]={1},d[91]={1};
 auto add=[](R *a,R p){for(int i=90;i>=1;i--)a[i]+=a[i-1]*p;};
 for(int i=0;i<q;i++)add(a,(i<4?4:1)/1024.L);
 for(int k=0;k<3;k++){
   failed[k]=0;
   for(int n=5;n<=5;n++){
    copy(a,a+91,d);
    if(33+k+n-2>=35)add(d,marker);
    if(33+k+n-2>=36)for(int z=1;z<band;z++)add(d,marker/2);
    failed[k]+=H[k][n]*d[n];
   }
  }
 copy(a,a+91,d);for(int h=0;h<band;h++)add(d,marker*(h==0&&band>=7?2:1));
 for(int h=0;h<5;h++)add(d,h==0?1.L/32:1.L/64);
 for(int t=0;t<4;t++){
  second[t]=0;
  for(int i=3;i<=q+band+5;i++)second[t]+=G2[t][i]*(i>=target+11-(37+t)?d:a)[i];
 }
}

R forced(int t,int n,int r,int m,int x){
 r=min(n,r);m=min(r,m);
 auto &cached=memo[t][n][r][m][x];
 if(cached)return cached;
 R a[33]={1};
 auto add=[&](int p){for(int i=32;i>0;i--)a[i]+=a[i-1]*p/2048;};
 for(int i=0;i<n;i++)add(i<m?8:i<r?2:1);
 R raw[33];copy(a,a+33,raw);
 for(int i=0;i<band;i++)add(max(1.L,ldexp(marker,11+9+target-41-t+(i==0&&band>=7))));
 for(int i=0;i<5;i++)add(i==0?64:32); R fee=(41+t+1>=target+9?a:raw)[3]*F[t][3];
 for(int i=0;i<x;i++)add(i==0?8:2);
 for(int i=0;i<x;i++){R p=i==0?8:2;for(int n=32;n>=1;n--)raw[n]+=raw[n-1]*p/2048;}
 for(int i=4;i<=32;i++)fee+=(41+t+i-2>=target+9?a:raw)[i]*F[t][i];
 return cached=fee;
}

unordered_map<unsigned long long,R> fees37;
R aligncost(int t,int m,int x,int y,int z,int tag,int active){
 unsigned long long key=((((((t*80ULL+m)*30+x)*30+y)*30+z)*8+tag)*30+active);
 auto hit=fees37.find(key); if(hit!=fees37.end())return hit->second;
 int tx=tag&1,ty=tag>>1&1,tz=tag>>2;
 R total=0;
 for(int i=band;i<=band;i++){
  int top=i-2;
  R p[11]={1};
  auto add=[&](int v){for(int j=i;j>=1;j--)p[j]+=p[j-1]*v/2048;};
  bool useY=(t-17+top>=9-ty);
  bool markY=ty&&useY;
  int recent=min(m,(useY?y:0)+(t<=34?z:0));
  for(int h=0;h<m;h++)add(!h&&markY?8:tz&&h==markY?4:h<recent?2:1);
  if(t-21+top>=9-tx)for(int h=0;h<x;h++)add(!h&&tx?8:2);
  if(t+top>=33)for(int h=0;h<active;h++)add(h?2:8);
  total+=p[i]*F32[i];
 }
 return fees37[key]=total;
}
using Grid=unordered_map<uint32_t,R>;

R choose[T][T];
R pwr(R x,int n){R a=1;while(n){if(n&1)a*=x;x*=x;n>>=1;}return a;}
int main(int argc,char **argv){
 data(false);partial();copy_n((R*)partialK,8*340000,(R*)preK);fill_n((R*)partialK,8*340000,0.L);partial();
 for(int k=0;k<N;k++)for(int a=0;k+a<N;a++)for(int b=0;k+a+b<N;b++){
  R *v=grant32+ik[k][a][b];v[0]=1;
  for(int i=0;i<k;i++)step(v,i,15.L/16,1.L/16);
  for(int i=0;i<a;i++)step(v,k+i,122.L/16,6.L/16);
  for(int i=0;i<b;i++)step(v,k+a+i,104.L/16,24.L/16);
 }cout<<setprecision(15);
 for(int n=0;n<T;n++){
  choose[n][0]=1;
  for(int k=1;k<=n;k++)choose[n][k]=choose[n-1][k-1]+choose[n-1][k];
 }
 unordered_map<int,Grid> saved; unordered_map<int,R> weights={{1629,131111506045168447950877161248.L},{1630,45274952035471614564710786762.L},{1631,15129854537522928687418200861.L},{1632,4898050086947746757229739620.L},{1634,2006112914628359466308018036.L},{1637,189744690647046772546309036.L},{1644,4134307909574543736921378.L},{1652,219702984525586399698.L},{1660,782429154535955.L},{1668,848462555.L},{3229,1412412606452276719841019288770.L},{3230,574747496342962962640839377549.L},{3231,230480977879201127343086530616.L},{3232,89537466809711841748763248108.L},{3233,33729550760119195677272235370.L},{3234,12332505944660905839755064587.L},{3235,4380291195464480645558787359.L},{3237,2020790422833183730107452913.L},{3240,235718966219374893422248066.L},{3246,7062206851755725070661586.L},{3272,3209452620939517905748.L},{6429,1013462290622239559181922657889.L},{6430,473073651663446216646960419666.L},{6431,208388433208920062264982329799.L},{6432,92282377208086338125325154361.L},{6433,41716299161150667776738854743.L},{6434,18303232475984224397256213272.L},{6436,11033840356240204088799276233.L},{6438,1814995058264059261636981563.L},{6442,304686645506617491225810836.L},{6452,4923471723765478512495789.L},{6477,34784486740519454347.L}}; for(target=26;target<=26;target++)for(band=3;band<=6;band++){
  if(argc>3&&atoi(argv[3])&&atoi(argv[3])!=band)continue;
  if(argc>4&&atoi(argv[4])&&atoi(argv[4])!=target)continue;
  rho=max(1.L/32,ldexp(1.L,band-2+(band>=7)-(44-target)));
  marker=ldexp(1.L,band-2-9);
  fees37.clear();guards();fill_n((R*)memo,sizeof(memo)/sizeof(R),0.L);
 for(int id:{1629,1630,1631,1632,1634,1637,1644,1652,1660,1668,3229,3230,3231,3232,3233,3234,3235,3237,3240,3246,3272,6429,6430,6431,6432,6433,6434,6436,6438,6442,6452,6477}){
  int layer=id<3200?0:id<6400?1:2, q=id%100;
  R eps=ldexp(1.L,-140+max(0,(q-30)/3)-2*layer);
  int u=16<<layer;if(argc>=2&&atoi(argv[1])!=u)continue;if(argc>=3&&atoi(argv[2])&&atoi(argv[2])!=q)continue;
  Grid A,B,backup;R tailcost[3]={};
  R skip=0;
  for(int k=0;k<=q;k++){
   R p=choose[q][k]*pwr(1.L/u,k)*pwr(1-1.L/u,q-k);
   if(k<=28) A[k<<22]=p;
  }
  compute(q+1);
  if(saved.count(id))A=saved[id];
  for(int j=saved.count(id)?6:0;j<14;j++){
   if(j==6){if(!saved.count(id))saved[id]=A;eps=max(eps,3e-12L/weights[id]);}
   if(j==6)skip=0;
   if(j==8){
    Grid C;
    for(auto [h,v]:A)if(h&1){
     R aligned=ldexp(1.L,-7);
     C[h-1+(1<<22)]+=v*aligned;
     if(target!=36)C[h-1+(1<<16)]+=v;
    }
    A.swap(C);q+=2;
   }
   if(j==9)q+=band;if(j==10)q+=6;
   int cap=j>=10?37:j==9?min(37,30+band):j==8?30:28;
   int slot=min(j,10);
   if(j==10)backup=A;
   if(j>10)A=backup;
   auto &L=K[j==0?0:j==1?1+layer:j<8?4:j==8?5:j<10||j==13?5:j-4];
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
    if(j==8){
      E-=rate;D+=marker/2-rate;ny+=1;both-=1;
    }
    if(j>=9){
     R shadow=j==9?(target==30?marker/2:weightedJ[band]/2048):(totalJ[band]+7*band+(band>=7?(1<<(band-2)):0))/(1<<(41-target));
     if(j==9){
       E+=(totalJ[band]+(band>=7?(1<<(band-2)):0))/2048;
       D+=(totalJ[band]+(band>=7?(1<<(band-2)):0))/2048;
      }else {shadow+=4.L/128;E+=shadow;D+=shadow;}
    }
    R omitted=v;
    for(int r=0;r<=cap-k-x;r++){
     if(r+k>=N||omitted<eps){skip+=min(v,omitted);break;}
     int rem=min(y,cap-k-x-r),newtag=2*((tag&1)|(rem?(tag&2):0));
     int base=((k+r)<<16)+(x<<10)+(rem<<4)+(newtag<<1);
     // Maclaurin applied to the labels eligible on both halves.
     R top[N]={};top[0]=v;
     for(int t=1;t<=min(both,r);t++)top[t]=top[t-1]*E*(both-t+1)/(both*t);
     R early[N]={};
     for(int b=0;b<=min(ny,r);b++){
      R w=top[r-b]*choose[ny][b]*(b?pwr((D-E)/ny,b):1.L);
      for(int a=0;a<=r-b;a++)early[a]+=w*choose[r-b][a];
     }
     for(int a=0;a<=min(r,both);a++){
      R w=early[a];if(!w)continue;
      int b=r-a,idx=ik[k][a][b];
      for(int out=0;out<2;out++)for(int hit=j==7?0:e;hit<2;hit++){
       if((j==6&&!out)||(j==7&&(!e||!out||hit))||(j==8&&out))continue; if(hit&&a<2&&b<2)continue;
       R *ker=j==6?preK[e][out][hit]+idx:j==7?grant32+idx:j==8?K[9][e][1][hit]+idx:L[e][out][hit]+idx;
       R use=w;
       if(j==6)use*=aligncost(target,q-k-x-r,x,y,z,tag,k+r);
       if(j>=10&&j<13)use*=forced(j-10,q-k-x-r,y+z,m,tag&1?x:0);
       for(int i=0;i<=k+r;i++){
        int pos=base+(i*((1<<22)-(1<<16)))+2*hit;
        auto add=[&](R v,int where){if(v>eps)B[where]+=v;else skip+=v;};
        if(j==8){
         R a0=0,b0=0;
         for(int g=0;g<3;g++){
          R u=use*K[9+g][e][1][hit][idx+i]*failed[g];
          a0+=ldexp(u,g-3);b0+=u;
         }
         add(a0,pos+(1<<22));add(b0,pos+(1<<16));
         }else add(use*ker[i],pos+out+(j==9?1<<16:0));
        if(j==9&&out){
         R aligned=0,absent=0;
         for(int d=0;d<4;d++){
          R v=use*K[9+d][e][1][hit][idx+i]*second[d];
          R c=ldexp(1.L,d-3);
          aligned+=v*c;absent+=v*(1-c);
         }
         add(aligned,pos+(1<<22));add(absent,pos+(1<<16));
        }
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
    auto gd=gd2[k][z+newer*y][l];
    if(newer){gd.m=2*gd.m-gd2[k][z+y-1][l].m;gd.s=2*gd.s-gd2[k][z+y-1][l].s;}
    tailcost[j-10]+=v*(gd.m+(gd.s-gd.m)/(1<<(13-j)));
   }
   swap(A,B);
   if(argc>5)cerr<<j<<" states "<<A.size()<<" skip "<<skip<<endl;
  }
  R out=0,last=0,deep=0;
  for(auto [h,v]:A){
   int k=h>>22,x=h>>16&63,y=h>>10&63,z=h>>4&63,tag=h>>1&7,e=h&1;
   int l=q-k-x-y-z,marked=tag>>2,newer=(tag>>1)&1;
   auto base=gd2[k][z+newer*y][l];
   if(newer){
    base.m=2*base.m-gd2[k][z+y-1][l].m;
    base.s=2*base.s-gd2[k][z+y-1][l].s;
   }
   R fee=(4*z*(z-1)+4*z*l+l*(l-1)+marked*(24*(z-1)+12*l))/4194304.L;
   if(e){
    int Btotal=band+5;R shadow=2048*rho;
    if(target<=35)fee+=(2*Btotal*shadow*(2*z+6*marked+l)+Btotal*(Btotal-1)*shadow*shadow)/4194304.L;
    last+=v*base.s*fee;
    R A=2*z+6*marked+l,B=4*z+l+8*newer*y;
    R AB=8*z+24*marked+l,ABB=4*(AB-l)+l;
    R BB=16*z+l+64*newer*y,BBB=64*z+l+512*newer*y;
    R S=shadow;
    A+=Btotal*S;B+=Btotal*S;AB+=Btotal*S*S;ABB+=Btotal*S*S*S;BB+=Btotal*S*S;BBB+=Btotal*S*S*S;
    R trip=(3*(A*(B*B-BB)-2*(AB*B-ABB))+2*(B*B*B-3*B*BB+2*BBB))/8589934592.L;
    assert(trip>=0);
    deep+=v*base.s*trip;
   }else out+=v*base.m;
  }
  cout<<u<<" "<<q-8-band<<" "<<target<<" "<<band<<" "<<out<<" "<<last<<" "<<deep<<" "<<tailcost[0]<<" "<<tailcost[1]<<" "<<tailcost[2]<<" "<<skip<<endl;
  }
 }
}
