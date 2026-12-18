#include <algorithm>
#include <cmath>
#include <cassert>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <unordered_map>
#include <array>
#include <cstdlib>
using namespace std;
using R=long double;
constexpr int N=31, L=28, Q=80;
R K[5][2][2][3][160000],C[Q][Q],g[3][29];
int ik[N][N][N],ix[N][N][N][N];
#include "pack_high_k.inc"
using Coh=array<R,27>;
struct Grid{Coh a[2][36000];};
Grid T[2];
struct Activation{ R p[29][29]={}; };
int code(int k,int x,int y,int z,int tag){return ((((k*32+x)*32+y)*32+z)*27+tag);}
R eps=1e-48L;
R cost[4][4][31][11][Q];
void charge(int q,int end,int lag,int k,int x,int y,int z,int tag,R mass,int j){
 bool aligned=lag==0;
 int l=q+1-k-x-y-z;
 assert(l>=0);
 int tx=aligned?tag%3:0,ty=aligned?tag/3%3:tag%3,tz=aligned?tag/9:tag/3%3,told=aligned?0:tag/9;
 if(!j){assert(!y&&!z);l+=x;x=0;} // overridden below for early slots
 R u[Q]={1},v[Q]={1};
 int r=0,h=0;
 auto add=[&](int count,int a,int b,int rest,bool active){
  R* p=active?u:v;
  int &n=active?r:h;
  for(int i=0;i<count;i++){
   R rate=(i==0?a:i==1?b:rest)/2048.L;
   n++;
   for(int t=n;t>=1;t--)p[t]+=p[t-1]*t*rate;
  }
 };
 if(!j){ // Recover departed count from tag parameter supplied by caller.
  x=tag;l-=x;tx=ty=tz=told=0;
 }
 for(int p=0;p<4;p++){
  bool yc=p&1,xc=p&2;
  int xlow=aligned?9-tx:7+lag,ylow=5+lag-ty;
  int lo=max(3,max(xc?xlow:3,yc?ylow:3));
  int hi=min(10,min(xc?10:xlow-1,yc?10:ylow-1));
  if(!j){if(p!=3)continue;lo=3;hi=10;}
  hi=min({hi,q,l+z+(yc?y:0)+(xc?x:0)});
  if(hi<lo)continue;
  fill_n(u+1,Q-1,0.L);fill_n(v+1,Q-1,0.L);r=h=0;
  int prior=told&&lag==3?4:2;
  add(l,1,1,1,true);
  add(z,max(prior,2<<tz),min(prior,2<<tz),2,true);
  add(y,2<<ty,2,2,yc);add(x,2<<tx,2,2,xc);
  R factor=mass*(aligned&&tx==2?2:1);
  for(int m=lo;m<=hi;m++){
   R* d=cost[lag][end][k][m];
   for(int i=0;i<=r-m;i++){
    R a=factor*u[m+i];for(int b=0;b<=h;b++)d[i+b]+=a*C[i+b][i]*v[b];
   }
  }
 }
}
void price(int layer,int q){
 int u=16<<layer,lim=min(q,L);
 auto *A=T,*B=T+1;
 fill_n(reinterpret_cast<R*>(A),sizeof(Grid)/sizeof(R),0.L);
 for(int k=0;k<=lim;k++)A->a[0][ix[k][0][0][0]][0]=C[q][k]*powl(1.L/u,k)*powl(1-1.L/u,q-k);
 for(int j=0;j<7;j++){
  R skipped=0;
  int block=j==0?0:j==1?1+layer:4;
  fill_n(reinterpret_cast<R*>(B),sizeof(Grid)/sizeof(R),0.L);
  fill_n((R*)cost,sizeof(cost)/sizeof(R),0.L);
  unordered_map<int,Activation> rates;
  unordered_map<int,R> post[4][4];
  R rate=0;
  for(int t=max(7-layer,4*j);t<4*j+4;t++){
   long long D=1LL<<t;
   rate=max(rate,((u*D+2048)/2049-D/2049)/(2.L*D*(u-1)));
  }
  if(j>=3)rate=max(rate,1.L/4096);
  for(int e=0;e<2;e++)for(int k=0;k<=lim;k++)for(int x=0;x<=lim-k;x++){
   unordered_map<int,R> normal,hold;
   for(int y=0;y<=lim-k-x;y++)for(int z=0;z<=lim-k-x-y;z++){
    auto &row=A->a[e][ix[k][x][y][z]];
    int l=q-k-x-y-z;
    for(int tag=0;tag<27;tag++){
     R v=row[tag];if(!v)continue;if(v<eps){skipped+=v;continue;}
     int ty=tag/3%3,tz=tag/9,tx=tag%3;
     int key=(((y*32+z)*81+l)*9+tag/3);
     auto [ptr,fresh]=rates.try_emplace(key);
     auto &w=ptr->second.p;
     if(fresh){
      int n=0;
      auto add=[&](R a,R b){
       n++;
       for(int i=min(L,n);i>=0;i--)for(int h=min(L,n)-i;h>=0;h--){
        if(i)w[i][h]+=w[i-1][h]*a;
        if(h)w[i][h]+=w[i][h-1]*b;
       }
      };
      w[0][0]=1;
      for(int i=0;i<l;i++)add(rate,rate);
      for(int i=0;i<z;i++){R r=(i?1:1<<tz)/2048.L;add(r,r);}
      for(int i=0;i<y;i++){R r=(i?1:1<<ty)/2048.L;add(ty==2?r:0,r);}
     }
     R omit=v;
     R mu=16*(2*l*rate+(2*z+(ty==2?2:1)*y+12)/2048.L);
     for(int r=0;r<=lim-k-x;r++){
      if(omit<eps){skipped+=omit;break;}
      omit*=mu/(r+1);
      int rem=min(y,lim-k-x-r),mrg=min(y+z,q-k-x-r);
      for(int a=0;a<=r;a++){
       R value=v*w[a][r-a];if(!value)continue;
       int ab=r*32+a;
       normal[(ab*32+rem)*9+tx+3*(rem?ty:0)]+=value;
       if(k+r<=q-3)hold[(ab*32+mrg)*27+tx+(mrg?3*ty+9*tz:0)]+=value;
      }
     }
    }
   }
   for(auto [key,mass]:normal){
    int tag=key%9,y=key/9%32,ab=key/288,a=ab%32,r=ab/32;
    int pos=ik[k][a][r-a];
    for(int out=0;out<2;out++)for(int hit=2*e;hit<3;hit++){
     auto p=K[block][e][out][hit]+pos;
     for(int i=0;i<=k+r-(hit>0);i++)if(p[i]>0)
      B->a[out][ix[i][k+r-i][x][y]][3*tag+hit]+=mass*p[i];
    }
   }
   for(auto [key,mass]:hold){
    int tag=key%27,z=key/27%32,ab=key/(27*32),a=ab%32,r=ab/32;
    int pos=ik[k+1][a][r-a];
    for(int lag=1;lag<=3;lag++){
     if(4*j+4-lag>26||(!j&&lag==3))continue;
     if(!j)continue;
     for(int end=0;end<=lag;end++){
     R *p=Z[block][lag][e][end]+pos;
     for(int i=0;i<=k+r+1;i++)if(p[i]>0){
      R val=mass*p[i];
      if(val<eps)skipped+=val;
      else post[lag][end][code(i,k+r+1-i,x,z,tag)]+=val;
      }
     }
    }
   }
  }
  if(j<6)for(int k=0;k<=lim;k++)for(int x=0;x<=lim-k;x++)for(int y=0;y<=lim-k-x;y++)for(int z=0;z<=lim-k-x-y;z++){
   auto &row=B->a[1][ix[k][x][y][z]];
   for(int tag=0;tag<27;tag++)if(row[tag]>0){
    if(row[tag]<eps)skipped+=row[tag];
    else charge(q,0,0,k+1,x,y,z,j?tag:x,row[tag],j);
   }
  }
  for(int lag=1;lag<=3;lag++)for(int end=0;end<=lag;end++)for(auto [key,mass]:post[lag][end]){
   int h=key/27,z=h%32,y=h/32%32,x=h/1024%32,k=h/32768;
   charge(q,end,lag,k,x,y,z,j?key%27:x,mass,j);
  }
  for(int lag=0;lag<=3;lag++){
   int t=4*j+4-lag;if(t<5||t>26)continue;for(int end=0;end<=lag;end++)
   for(int m=3;m<=10;m++)for(int k=0;k<=q+1-m;k++){
    cout<<t<<" "<<u<<" "<<q<<" "<<k<<" "<<end<<" "<<m;
    R factor=powl(g[layer][t],m);
    for(int f=0;f<=q+1-k-m;f++){
     cout<<" "<<(k<N?cost[lag][end][k][m][f]*factor:0);
     factor*=g[layer][t];
    }
    cout<<"\n";
   }
  }
  cerr<<u<<" "<<q<<" "<<j<<" "<<skipped<<"\n";
  swap(A,B);
 }
}
int main(int argc,char**argv){
 int n=0;
 for(int k=0;k<=L;k++)for(int x=0;x<=L-k;x++)for(int y=0;y<=L-k-x;y++)for(int z=0;z<=L-k-x-y;z++)ix[k][x][y][z]=n++;
 assert(n<=36000);int pos=0;for(int k=0;k<N;k++)for(int a=0;a+k<N;a++)for(int b=0;b+a+k<N;b++){ik[k][a][b]=pos;pos+=1+k+a+b;}assert(pos<=160000);
 for(int i=0;i<Q;i++){C[i][0]=1;for(int h=1;h<=i;h++)C[i][h]=C[i-1][h-1]+C[i-1][h];}
 ifstream in("rates.dat");for(auto &s:g)for(int j=1;j<=28;j++)in>>s[j];
 assert(in);tables();special();cout<<setprecision(17);
 if(argc>=4)eps=atof(argv[3]);
 for(int layer=0;layer<3;layer++)if(argc<3||atoi(argv[2])==(16<<layer))price(layer,atoi(argv[1]));
}
