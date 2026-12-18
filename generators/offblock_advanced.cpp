#include <fstream>
#include <array>
#include <iostream>
#include <cassert>
#include <cmath>
#include <algorithm>
#include <iomanip>
using namespace std;
using R=long double; R fees[3][32];
constexpr int N=32;
int band; R site; int bound32[4][6]={{4,2,2},{8,4,4,2},{16,8,8,4,4},{32,16,16,8,8,4}};
int mlo(){return band;}
int mhi(){return band;}

// Sorted envelope, units of 1/2048. x, y, z and tags are from the previous block.
long double costCached[3][32][32][32][2][3][2];
R forcedfee(int j,int m,int x,int y,int z,int tag){
 int ty=tag/3%3,tz=tag/9;
 int recent=min(m,y+(j==12?0:z));
 int ny=(tag%3==2)?x:0;
 int fast=(j==10&&tz>0);
 R &memo=costCached[j-10][m][ny][recent][fast][ty][0];
 if(memo)return memo-1e-30L;
 R a[32]={1},f=0;
 auto add=[&](R p){for(int h=31;h>=1;--h)a[h]+=a[h-1]*p/2048;};
 for(int h=0;h<m;h++){
  R p=h<recent?2:1;
  if(!h&&ty)p=ty==2?8:4;
  if(fast&&h==(ty!=0))p=4;
  add(p);
 }
 // At degree three, all markers are at j=0 or 1. None can use a prior x label.
 R orig=a[3];
 for(int i=0;i<band;i++)add(4*bound32[band-3][i]);
 f=(j>=10?a[3]:orig)*fees[j-10][3];
 for(int h=0;h<ny;h++)add(h?2:8);
 for(int r=4;r<=31;r++)f+=a[r]*fees[j-10][r];
 if(j==10)f+=4*site*31/256;
 if(j==11)f+=2*(site+band*site/2*(31/256.L+band*site/4));
 if(j==12)f+=band*site/2*(1+31/256.L+band*site/4);
 memo=f+1e-30L;
 return f;
}

R mark40[32],carryFee[4][32];
// Apply to the prefix failure state of the penultimate block.
#include <unordered_map>
unordered_map<unsigned long long,R> memoPen;
R penfee(int m,int x,int y,int z,int tag,int active){
 const int t=40;
 int tx=tag%3,ty=tag/3%3,tz=tag/9;
 unsigned long long key=((((((m*30ULL+x)*30+y)*30+z)*27+tag)*30+active));
 auto hit=memoPen.find(key);if(hit!=memoPen.end())return hit->second;
 R sum=0;
 for(int top=1;top<=8;top++){
  int next=top==8?10:top+2;
  R a[30]={1};int labelled=0;
  auto add=[&](R p){labelled++;for(int i=min(labelled,next);i>=1;i--)a[i]+=a[i-1]*p/2048;};
  bool useY=(t-29+top>=10-ty);
  int recent=min(m,(useY?y:0)+(t==40?0:z));
  bool tagged=useY&&ty;
  for(int i=0;i<m;i++){
   R p=i<recent?2:1;
   if(i==0&&tagged)p=ty==2?8:4;
   if(t==37&&tz&&i==tagged)p=4;
   add(p);
  }
  if(t-33+top>=10-tx)for(int i=0;i<x;i++)add(!i&&tx?(tx==2?8:4):2);
  if(top>=5)for(int i=0;i<active;i++)add(i?2:8);
  for(int i=top+2;i<=next;i++)if(i>=mlo()&&i<=mhi())sum+=a[i]*mark40[i];
 }
 return memoPen[key]=sum;
}

R promote40(int x,int y,int z,int l,int tag){
 int tx=tag%3,ty=tag/3%3,tz=tag/9;
 R a[32]={1};
 auto add=[&](R p){for(int m=29;m>=1;--m)a[m]+=a[m-1]*p/2048;};
 for(int i=0;i<l;i++)add(1);
 for(int i=0;i<z;i++)add(i==0&&tz==2?8:i==0&&tz==1?4:2);
 if(ty==2)for(int i=0;i<y;i++)add(i==0?8:2);
 R f=a[3]*mark40[3];
 if(ty!=2)for(int i=0;i<y;i++)add(i==0&&ty?4:2);
 for(int i=0;i<x;i++)add(i==0?8:2);
 for(int i=4;i<=10;i++)f+=a[i]*mark40[i];
 return f;
}
R terminal44(int y,int z,int l,int ty,int tz){
 R a[4]={1};
 auto add=[&](R p){for(int m=3;m>=1;--m)a[m]+=a[m-1]*p/2048;};
 for(int i=0;i<l;i++)add(1);
 for(int i=0;i<z;i++)add(i==0&&tz==2?8:4);
 for(int i=0;i<band;i++)add(4*bound32[band-3][i]); R pair=2*a[2];
 if(ty==2)for(int i=0;i<y;i++)add(8);
 return pair+36*a[3]+band*site/2;
}

struct Cell { R m=0,s=0; };
Cell tail[N][N][N],tight[N][N][N];
int ix[N][N][N][N],ik[N][N][N];long long C[37][37];
R K[12][2][2][3][160000];
void step(R *v,int n,R a,R b){
 if(n==N-1)return;
 v[n+1]=v[n]*b;
 for(int j=n;j>0;j--)v[j]=v[j]*a+v[j-1]*b;
 v[0]*=a;
}
R Z[5][4][2][2][160000],M[4][2][52360][27],hold[376992][27];
void special(){
 ifstream cin("offblock_rank.dat");
 for(int block=1;block<=4;block++)for(int lag=1;lag<=3;lag++)for(int mask=0;mask<16;mask+=1<<max(0,4-block))for(int out=0;out<2;out++){
  if(mask&(2<<(3-lag)))continue;int n,r;cin>>n>>r;assert(cin);
  int h=2*__builtin_popcount(mask&3),l=2*__builtin_popcount(mask>>2);
  auto &tab=Z[block][lag][mask&1][out];
  while(n--){
   R one,two,a,b,c,d,e,f;cin>>one>>two>>a>>b>>c>>d>>e>>f;
   one/=r;two/=r*r;a/=16*r;b/=16*r;c/=16*r;d/=16*r;e/=16*r;f/=16*r;
   
   R A[N]={1};
   int m=0;
   for(int j=0;j<4;j++)if(mask>>j&1){
    R drop,keep;cin>>drop>>keep;
    step(A,m++,drop/(4*r),keep/(4*r));
   }
   R drop,keep;cin>>drop>>keep;
   step(A,m,drop/(16*r),keep/(16*r)); if(!one)continue;
   for(int k=0;k+h+l<=25;k++){
    R B[N];copy(A,A+k+m+2,B);
    for(int j=h;j+k+l<=25;j++){
     if(j>h&&!(c||d))break;
     R D[N];copy(B,B+k+m+j-h+2,D);
     for(int t=l;t+j+k<=25;t++){
      if(t>l&&!(e||f))break;
      R w=one;
      for(int g=0;g<h;g++)w*=j-g;
      for(int g=0;g<l;g++)w*=t-g;
      int limit=k+j+t-m+1;
      R *p=tab+ik[k+1][j][t];
      for(int i=0;i<=limit;i++)p[i]+=w*D[i];
      step(D,limit,e,f);
     }
     step(B,k+m+j-h+1,c,d);
    }
    step(A,k+m+1,a,b);
   }
  }
 }
 string extra;assert(!(cin>>extra));cerr<<"special loaded"<<endl;
}
void tables(){
 for(int block=0;block<12;block++)for(int flag=0;flag<2;flag++)for(int mask=0;mask<(flag?16:1);mask+=1<<max(0,4-block))for(int out=0;out<2;out++){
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
 for(int b=0;b<12;b++)for(auto &j:K[b])for(auto &p:j)for(auto &t:p)for(auto &v:t)v=max(0.L,v);
 for(auto &block:K)for(auto &tab:block[0])for(int i=0;i<160000;i++)
  tab[1][i]=max(0.L,(tab[1][i]-tab[0][i])/2);
 int n;cin>>n;
 while(n--){
  R u;cin>>u; u/=1020;
  R hit[7],b=0;
  for(int i=0;i<7;i++){cin>>hit[i];hit[i]/=1020;b+=hit[i];}
  R u2=u; if(band<7)for(int i=0;i<band;i++)u*=1-b*bound32[band-3][i]/512.L;
  for(int k=0;k<N;k++,u*=1-hit[0]){
   R x=u;
   for(int z=0;k+z<N;z++,x*=1-b/256){
    R m=x;
    for(int l=0;k+z+l<N;l++,m*=1-b/2048){
     auto &t=tail[k][z][l];t.m+=m;t.s+=m*(1-hit[0]);
    }
   }
  }
  for(int k=0;k<N;k++,u2*=1-hit[0]){
   R x=u2;
   for(int z=0;k+z<N;z++,x*=1-b/512){
    R m=x;
    for(int l=0;k+z+l<N;l++,m*=1-b/2048){
     auto &t=tight[k][z][l];t.m+=m;t.s+=m*(1-hit[0]);
    }
   }
  }
 }
}
using Rates=R[N][N];
Rates rates[52360];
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

R cen[6][29][29][4][4];struct State{R v[52360][27];};
State A[2][2];R B[376992][9];
array<R,8> price(int layer,int q,R scale){
 fill_n((R*)cen,sizeof(cen)/sizeof(R),0.L); const int u=16<<layer;
 fill_n((R*)A,sizeof(A)/sizeof(R),0.L);
 for(int k=0;k<=q;k++)A[0][0].v[ix[k][0][0][0]][0]=C[q][k]*powl(1.L/u,k)*powl(1-1.L/u,q-k);
 array<R,8> ans{};
 static State backup[2][2];
 for(int j=0;j<6;j++){
  if(j==8){
   fill_n((R*)backup,sizeof(backup)/sizeof(R),0.L);
   for(int k=0;k<=q;k++)for(int x=0;x<=q-k;x++)for(int y=0;y<=q-k-x;y++)for(int z=0;z<=q-k-x-y;z++)
   for(int tag=0;tag<27;tag++){
    int idx=ix[k][x][y][z];R mass=A[1][0].v[idx][tag]+A[1][1].v[idx][tag];
    if(mass){
      backup[0][0].v[ix[k+1][x][y][z]][tag]+=mass;
      backup[0][0].v[ix[k][x+1][y][z]][tag]+=0;
    }
   }
   q++;
   copy_n((R*)backup,sizeof(backup)/sizeof(R),(R*)A);
  }
  if(j==10&&band>=7){
    for(int k=0;k<=q+1;k++)for(int x=0;x<=q+1-k;x++)for(int y=0;y<=q+1-k-x;y++)for(int z=0;z<=q+1-k-x-y;z++)
    for(int tag=0;tag<27;tag++)for(int d=0;d<2;d++){
      int n=ix[k][x][y][z]; R pair=q*(q-1)/65536.L;
      ans[3]+=A[0][d].v[n][tag]+A[1][d].v[n][tag]*pair;
    }
    return ans;
  }
  if(j==10){++q;copy_n((R*)A,sizeof(A)/sizeof(R),(R*)backup);}
  if(j>10)copy_n((R*)backup,sizeof(A)/sizeof(R),(R*)A);
  int slot=min(j,10);
  fill_n((R*)M,sizeof(M)/sizeof(R),0.L);
  auto &L=K[j==0?0:j==1?1+layer:j<8?4:j<10||j==13?5:j-1];
  R rate=0;
  for(int t=max(7-layer,4*slot);t<4*slot+4;t++){
   long long D=1LL<<t;
   rate=max(rate,((u*D+2048)/2049-D/2049)/(2.L*D*(u-1)));
  }
  if(j>=3)rate=max(rate,1.L/4096);
  makeRates(rate,q);
  static State next[2][2];
  fill_n((R*)next,sizeof(next)/sizeof(R),0.L);
  for(int e=0;e<2;e++)for(int done=0;done<2;done++){
   fill_n((R*)B,C[q+5][5]*9,0.L);fill_n((R*)hold,C[q+5][5]*27,0.L);
   for(int k=0;k<=q;k++)for(int x=0;x<=q-k;x++)for(int y=0;y<=q-k-x;y++){
    int l=q-k-x-y;
    for(int z=0;z<=l;z++)for(int tag=0;tag<27;tag++){
     R v=A[e][done].v[ix[k][x][y][z]][tag];if(!v)continue;
     int ty=tag/3%3,tz=tag/9;
     assert((!ty||y)&&(!tz||z));
     int newer=ty==2,marked=newer+(tz==2),dy=ty==1,dz=tz==1;
     auto &w=rates[ix[newer?0:y-dy][z-(tz>0)+newer*(y-1)][l-z][marked]];
     for(int a=0;a<=l+newer*y;a++)for(int b=0;b<=l+y-a;b++){
      int rem=min(y,q-k-x-a-b),newtag=tag%3+(rem?3*ty:0);
      R u=w[a][b];
      if(b)u+=(dy+dz)*w[a][b-1]/1024;
      if(a&&dz)u+=w[a-1][b]/1024;
      if(dy&&dz&&b){
       if(a)u+=w[a-1][b-1]/1048576;
       if(b>=2)u+=w[a][b-2]/1048576;
      }
      if(u){
        B[rank5(k,a,b,x,rem)][newtag]+=v*u;
        int r=min(y+z,q-k-x-a-b);
        int code=tag%3+(r?3*ty+9*tz:0);
        if(k+a+b+3<=q)hold[rank5(k,a,b,x,r)][code]+=v*u;
      }
     }
    }
   }
   for(int k=0;k<=q;k++)for(int a=0;a<=q-k;a++)for(int b=0;b<=q-k-a;b++)
   for(int x=0;x<=q-k-a-b;x++)for(int y=0;y<=q-k-a-b-x;y++){
    int addr=rank5(k,a,b,x,y);
    if(j&&k+a+b<=q-3)for(int tag=0;tag<27;tag++){
      R t=hold[addr][tag];if(!t)continue;
      auto &Q=Z[j==1?1+layer:4];
      for(int lag=1;lag<=3;lag++)for(int out=0;out<2;out++){
       R* ptr=Q[lag][e][out]+ik[k+1][a][b];
       for(int i=0;i<=k+a+b+1;i++){
         if(ptr[i]>0)M[lag][out][ix[i][k+a+b+1-i][x][y]][tag]+=t*ptr[i];
       }
      }
    }
    for(int tag=0;tag<9;tag++){
     R t=B[addr][tag];if(!t)continue;
     if(j==8){
      for(int hit=2*e;hit<3;hit++)for(int d=0;d<4;d++){
       auto &J=K[d==3?5:6+d];
       for(int i=0;i<=k+a+b-(hit>0);i++)ans[4+d]+=t*J[e][1][hit][ik[k][a][b]+i];
      }
     }
     if(j==9){
      for(int hit=2*e;hit<3;hit++)for(int i=0;i<=k+a+b-(hit>0);i++){
       auto pos=ik[k][a][b]+i;
       auto idx=ix[i][k+a+b-i+1][x][y];
       for(int out=0;out<2;out++)
         next[out][done|(hit==2)].v[idx][3*tag+hit]+=t*L[e][out][hit][pos];
       for(int d=0;d<4;d++){
        auto &J=K[d==3?5:6+d];
        R v=t*J[e][1][hit][pos]*carryFee[d][q];
        R p=1.L/(1<<(3-d));
        next[0][1].v[ix[i+1][k+a+b-i][x][y]][3*tag+hit]+=v*p;
        next[0][1].v[idx][3*tag+hit]+=v*(1-p);
       }
      }
      continue;
     }
     for(int out=0;out<2;out++)for(int hit=2*e;hit<3;hit++)
      for(int i=0;i<=k+a+b-(hit>0);i++)next[out][done|(hit==2)].v[ix[i][k+a+b-i][x][y]][3*tag+hit]+=t*L[e][out][hit][ik[k][a][b]+i];
    }
   }
  }
  copy_n((R*)next,sizeof(next)/sizeof(R),(R*)A);


  if(!j)continue;
  for(int lag=1;lag<=3;lag++)for(int end=0;end<=1;end++)for(int k=0;k<=q-2;k++){
   R cost[11][32]={};
   for(int x=0;x<=q+1-k;x++)for(int y=0;y<=q+1-k-x;y++)for(int z=0;z<=q+1-k-x-y;z++){
     int l=q+1-k-x-y-z;
     for(int tag=0;tag<27;tag++){
       R mass=M[lag][end][ix[k][x][y][z]][tag];
       if(!mass)continue;
       int ty=tag%3,tz=tag/3%3,told=tag/9;
       assert((!ty||y)&&(!(tz||told)||z));
       int old=(told&&lag==3)?4:2;
       int pt=tz==2?8:tz==1?4:2;
       int z0=max(old,pt),z1=min(old,pt);
       // Split the ordered assignment polynomial into marker-eligible and remaining labels.
       for(int pass=0;pass<4;pass++){
        bool yc=pass%2,xc=pass/2;
        int lo=max(3,max(xc?7+lag:3,yc?5+lag-ty:3));
        int hi=min(10,min(xc?10:6+lag,yc?10:4+lag-ty));
        hi=min(hi,l+z+(yc?y:0)+(xc?x:0));
        if(lo>hi)continue;
        R u[32]={1},v[32]={1};
        int r=0,h=0;
        auto add=[&](int n,int a,int b,int rest,bool yes){
         R* p=yes?u:v;
         int &size=yes?r:h;
         for(int i=0;i<n;i++){
           R rate=(i==0?a:i==1?b:rest)/2048.L;
           size++;
           for(int f=size;f>=1;f--)p[f]+=p[f-1]*f*rate;
         }
        };
        add(l,1,1,1,true);
        add(z,z0,z1,2,true);
        add(y,ty==2?8:ty==1?4:2,2,2,yc);
        add(x,2,2,2,xc);
        for(int m=lo;m<=hi;m++)if(q>=m)
         for(int i=0;i<=r-m;i++)for(int b=0;b<=h;b++)
          cost[m][i+b]+=mass*C[i+b][i]*u[m+i]*v[b];
       }
     }
   }
   for(int m=3;m<=10&&m<=q&&k+m<=q+1;m++){
    cout<<4*j+4-lag<<" "<<u<<" "<<q<<" "<<k<<" "<<end<<" "<<m;
    for(int f=0;f<=q+1-k-m;f++)cout<<" "<<cost[m][f]*scale*1e6;
    cout<<"\n";
   }
  }
 }
 return ans;
}
int main(int argc,char**argv){band=atoi(argv[1]);site=1.L/(1<<(10-mhi()));
 int n=0;
 for(int k=0;k<N;k++)for(int x=0;x+k<N;x++)for(int y=0;x+y+k<N;y++)for(int z=0;x+y+z+k<N;z++)ix[k][x][y][z]=n++;
 assert(n<=52360); int pos=0;for(int k=0;k<N;k++)for(int a=0;a+k<N;a++)for(int b=0;b+a+k<N;b++){ik[k][a][b]=pos;pos+=1+k+a+b;} assert(pos<=160000);
 for(int j=0;j<=36;j++){C[j][0]=1;for(int h=1;h<=j;h++)C[j][h]=C[j-1][h-1]+C[j-1][h];}
 for(auto &p:mark40)cin>>p;for(int k=3;k<=10;k++)for(auto &v:carryFee)for(auto &p:v){R x;cin>>x;if(k==band)p=x;} for(auto &v:fees)for(auto &r:v)cin>>r; tables();special();
 cout<<setprecision(17);
 int i,q;R scale;

 while(cin>>i>>q>>scale){
  if((q%atoi(argv[2]))!=atoi(argv[3])) continue;auto a=price(i,q,scale);cerr<<i<<" "<<q<<endl;

 }
}
