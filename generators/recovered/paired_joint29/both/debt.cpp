// Positive four-word-cohort replay. Input weights already scaled to millionths.
// An omitted term is charged at most its entire mass at first omission.
#include "model.hpp"
#include <unordered_map>
#include <chrono>
using ID=uint64_t;
using Grid=unordered_map<ID,R>;
R choose[T][T];
struct Rates{
 R c[N][N]={};
 R S=0;
 int t=0;
 void append(int n,R early,R late){
  S+=n*(early+late);
  for(int i=0;i<n;i++){
   ++t;
   for(int j=min(t,N-1);j>=1;j--)for(int a=0;a<=j;a++){
    int b=j-a;
    if(a)c[a][b]+=early*c[a-1][b];
    if(b)c[a][b]+=late*c[a][b-1];
   }
  }
 }
 Rates(int y,int z,int l,int ty,int tz,R old,bool broad=false){
  if(broad){
    c[0][0]=1;
    append(z,1.L/2048,1.L/2048);
    return;
  }
  c[0][0]=1;
  bool yo=ty==2,ya=ty==1||(yo&&y>=2);
  bool zo=tz==2,za=tz==1||(zo&&z>=2);
  assert(y>=yo+ya&&z>=zo+za);
  append(yo,1.L/512,1.L/512);
  append(ya,0,1.L/1024);
  append(y-yo-ya,0,1.L/2048);
  append(zo,1.L/512,1.L/2048);
  append(za,1.L/1024,1.L/2048);
  append(z-zo-za,1.L/2048,1.L/2048);
  append(l,old,old);
 }
};
ID key(int k,int x,int y,int z,int tag,int flag){return (ID(k)<<32)+(x<<24)+(y<<16)+(z<<8)+(tag<<2)+flag;}
int cap;
constexpr int BIG=99;
void run(int u,int q,R weight,R eps){
 auto start=chrono::steady_clock::now();
 int layer=u==16?0:u==32?1:2;
 Grid A,B,P;
 R skip=0,large=0;
 long long states=0;int peak=0;
 for(int k=0;k<=q;k++){
  R v=weight*choose[q][k]*powl(1.L/u,k)*powl(1-1.L/u,q-k);
  if(k>=N)large+=v;else A[key(k,0,0,0,0,0)]=v;
 }
 for(int j=0;j<11;j++){
  int block=j==0?0:j==1?1+layer:j<8?4:5;
  R old=0;
  for(int t=max(7-layer,4*j);t<4*j+4;t++){
   long long D=1LL<<t;
   old=max(old,((u*D+2048)/2049-D/2049)/(2.L*D*(u-1)));
  }
  if(j>=3)old=max(old,1.L/4096);
  const auto& L=K[block];
  B.clear();P.clear();
  unordered_map<ID,Rates> cache;
  for(auto [key0,v]:A){
   if(v<=eps){skip+=v;continue;}
   int k=key0>>32,x=key0>>24&255,y=key0>>16&255,z=key0>>8&255;
   int tag=key0>>2&63,flag=key0&3;
   int ty=tag/3%3,tz=tag/9,tx=tag%3,l=q-k-x-y-z;
   bool broad=x==BIG||k+x+y+z>=cap;
   if(broad){
    if(x!=BIG)v*=(tx==2?(x>=2?8:4):tx+1)*(ty==2?(y>=2?8:4):ty+1)*(tz==2?(z>=2?8:4):tz+1);
    x=y=0;z=l=q-k;ty=tx=tz=0;
   }
   auto &w=cache.try_emplace(key(0,y,z,l,tag/3,broad),y,z,l,ty,tz,old,broad).first->second;
   R omitted=v;
   for(int d=0;d<=q-k-x;d++){
    if(k+d>=N){large+=min(v,omitted);break;}
    if(omitted<eps){skip+=omitted;break;}
    int rem=min(y,q-k-x-d);
    int nt=tx+(rem?3*ty:0);
    for(int a=0;a<=d;a++){
     R t=v*w.c[a][d-a];if(t==0)continue;
     P[key(k,d,broad?BIG:x,rem,nt,flag)+(ID(a)<<40)]+=t;
    }
    omitted*=16*w.S/(d+1);
   }
  }
  for(auto [key0,v]:P){
    int a=key0>>40,k=key0>>32&255,d=key0>>24&255,x=key0>>16&255,y=key0>>8&255;
    int tag=key0>>2&63,e=key0&1,done=key0&2;
    int b=d-a;
    for(int out=0;out<2;out++)for(int hit=2*e;hit<3;hit++){
     if(hit==2&&a<2&&b<2)continue;
     auto ker=L[e][out][hit]+ik[k][a][b];
     for(int i=0;i<=k+d-(hit>0);i++){
      R value=v*ker[i];

      bool broad=k+d+x+y>=cap;
      if(broad){
        int tx=tag%3,ty=tag/3;
        value*=(hit==2?(k+d-i>=2?8:4):hit+1)*(tx==2?(x>=2?8:4):tx+1)*(ty==2?(y>=2?8:4):ty+1);
      }
      if(value<=eps){skip+=value;continue;}
      B[broad?key(i,BIG,0,0,0,out|done|(hit==2?2:0)):key(i,k+d-i,x,y,3*tag+hit,out|done|(hit==2?2:0))]+=value;
      peak=max(peak,k+d);
     }
    }
  }
  states+=A.size();
  swap(A,B);
 }
 R direct=0,inner=0,terminal=0;
 for(auto [key0,v]:A){
  int k=key0>>32,x=key0>>24&255,y=key0>>16&255,z=key0>>8&255;
  int tag=key0>>2&63,e=key0&1,done=key0&2;
  int l=q-k-x-y-z;
  int marked=tag/9==2,newer=tag/3%3==2,alias=tag/9==1;
  bool broad=x==BIG;
  if(broad){
    l=0;y=x=0;z=q-k;
    newer=marked=alias=0;
  }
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
   base.m=4*more.m-3*base.m;base.s=4*more.s-3*base.s;
  }
  R fee=(4*z*(z-1)+4*z*l+l*(l-1)+(3*marked+alias)*(8*(z-1)+4*l)+(marked&&z>=2?4*(2*(z-2)+8+l):0))/4194304.L;
  // Lean Status.pairRate grants an age-two outer even at the first guard slot.
  fee+=16*newer*(2*z+l+6*marked+2*alias+2*(marked&&z>=2))/4194304.L;

  if(e)terminal+=v*base.s*fee;
  else if(done)inner+=v*base.m;
  else direct+=v*base.m;
 }
 double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
 cout<<u<<" "<<q<<" "<<direct<<" "<<inner<<" "<<terminal<<" "<<skip<<" "<<large<<" "<<states<<" "<<peak<<" "<<sec<<endl;
}
int main(int argc,char**argv){cap=atoi(argv[1]);
 init(false);cout<<setprecision(16);
 for(int n=0;n<T;n++){choose[n][0]=1;for(int k=1;k<=n;k++)choose[n][k]=choose[n-1][k-1]+choose[n-1][k];}
 int u,q;R w,eps;
 while(cin>>u>>q>>w>>eps)run(u,q,w,eps);
}
