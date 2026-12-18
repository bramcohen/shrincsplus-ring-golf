// Positive four-word-cohort replay. Input weights already scaled to millionths.
// An omitted term is charged at most its entire mass at first omission.
#include "model.hpp"
#include <unordered_map>
#include <chrono>
using ID=uint64_t;
using Grid=unordered_map<ID,R>;
R choose[T][T];
R tilt; int cap,cut,bump,keep,small,blast,burst;
#define N 74
int pos[N][N][N];
void setup(){
 int ix=0;
 for(int k=0;k<N;k++)for(int a=0;a+k<N;a++)for(int b=0;b+a+k<N;b++){pos[k][a][b]=ix;ix+=1+k+a+b;}
 assert(ix==3919225);
}
void bigstep(R *v,int n,R a,R b){
 if(n==N-1)return;
 v[n+1]=v[n]*b;
 for(int j=n;j>0;j--)v[j]=v[j]*a+v[j-1]*b;
 v[0]*=a;
}
R temp[5][2][1][3][3919225];
void coarse(){
 for(int b=0;b<5;b++)for(int flag=0;flag<2;flag++)for(int mask=0;mask<(flag?16:1);mask+=1<<max(0,4-b)){
  int start=max(0,4-b);
  int h=2*__builtin_popcount(mask&3),l=2*__builtin_popcount(mask>>2);
  for(int boost=0;boost<=(mask?2:0);boost+=2){
   int t=mask?boost:2*flag;
   R c=0,d=0,e=0,f=0;
   R A[N]={1};int m=0;
   for(int j=start;j<4;j++){
    R z=(1<<j)/8.L;
    (j<2?c:e)+=2+t-z;(j<2?d:f)+=z;
    if(mask>>j&1)bigstep(A,m++,4*(3+t-z),4*z);
   }
   for(int k=0;k+h+l<N;k++){
    R B[N];copy(A,A+k+m+1,B);
    for(int j=h;j+k+l<N;j++){
     R D[N];copy(B,B+k+m+j-h+1,D);
     for(int v=l;v+j+k<N;v++){
      R w=mask?.125L:1.L;
      for(int g=0;g<h;g++)w*=j-g;
      for(int g=0;g<l;g++)w*=v-g;
      int limit=k+j+v-m;
      if(k+j+v>=cut){
       for(int out=0;out<1;out++){
        R *a=temp[b][mask&1][out][mask?2:flag]+pos[k][j][v];
        for(int i=0;i<=limit;i++)a[i]+=w*D[i];
       }
      }
      bigstep(D,limit,e,f);
     }
     bigstep(B,k+m+j-h,c,d);
    }
    bigstep(A,k+m,15.L/16,1.L/16);
   }
  }
 }
 for(auto &block:temp)for(auto &tab:block[0])for(int i=0;i<3919225;i++)tab[1][i]=max(0.L,(tab[1][i]-tab[0][i])/2);
}
struct Rates{
 R c[N][N]={};
 R S=0;
 int t=0; R abc=1;
 void append(int n,R early,R late){
  S+=n*(early+late);abc*=powl(1+tilt*(early+late),n);
  for(int i=0;i<n;i++){
   ++t;
   for(int j=min(t,N-1);j>=1;j--)for(int a=0;a<=j;a++){
    int b=j-a;
    if(a)c[a][b]+=early*c[a-1][b];
    if(b)c[a][b]+=late*c[a][b-1];
   }
  }
 }
 Rates(int y,int z,int l,int ty,int tz,R old,bool universal){
  if(universal){
    c[0][0]=1;
    int high=min(l,2);append(high,1.L/512,1.L/512);l-=high;
    int mid=min(l,2);append(mid,1.L/1024,1.L/1024);l-=mid;
    append(l,1.L/2048,1.L/2048);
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
  append(l,z==cap?1.L/2048:old,z==cap||y==cap?1.L/2048:old);
 }
};
ID key(int k,int x,int y,int z,int tag,int flag){return (ID(k)<<32)+(x<<24)+(y<<16)+(z<<8)+(tag<<2)+flag;}
R G[12][12],F[12][12];
void prepare(){
 FILE *f=fopen("terminal.txt","r");int a,b,c,d;
 while(4==fscanf(f,"%d%d%d%d",&a,&b,&c,&d))
  for(int k=0;k<12;k++)for(int r=0;r<12;r++){
   R t=pow(1-a/1020.L,k)*pow(1-b/6120.L,r)/2080800.;
   G[k][r]+=t*c;F[k][r]+=t*d;
  }
 fclose(f);
}
int kc,rc,hc;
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
  if(j==2)old=16.L/61440;
  if(j==3)old=31.L/122880;
  if(j==4)old=481.L/1966080;
  const auto& L=K[block];
  B.clear();P.clear();
  unordered_map<ID,Rates> cache;
  for(auto [key0,v]:A){
   if(v<=eps){skip+=v;continue;}
   int k=key0>>32,x=key0>>24&255,y=key0>>16&255,z=key0>>8&255;
   int tag=key0>>2&63,flag=key0&3;
   int ty=tag/3%3,tz=tag/9,tx=tag%3,l=q-k-x-y-z;
   bool broad=(x==99);
   if(broad){x=0;y=0;z=0;l=q-k;}
   auto &w=cache.try_emplace(key(0,y,z,l,tag/3,broad),y,z,l,ty,tz,old,broad).first->second;
   R omitted=v;
   if(!broad&&j>=1&&q-k-x>=burst){
     for(int d=burst;d<=min(q-k-x,N-1-k);d++){
       R t=0;for(int a=0;a<=d;a++)t+=v*w.c[a][d-a];
       if(t==0)continue;
       P[key(k,d,99,0,0,flag)+(ID(99)<<40)]+=t;
     }
   }
   for(int d=0;d<=q-k-x;d++){
    if(d>=burst&&!broad&&j>=1)break;
    if(k+d>=N){large+=min(v,omitted);break;}
    if(omitted<eps){skip+=omitted;break;}
    int rem=min(y,q-k-x-d);
    int nt=tx+(rem?3*ty:0);
    for(int a=0;a<=d;a++){
     R t=v*w.c[a][d-a];if(t==0)continue;
     P[key(k,d,broad?99:x,rem,nt,flag)+(ID(a)<<40)]+=t;
    }
    omitted*=16*w.S/(d+1);
   }
  }
  for(auto [key0,v]:P){
    int a=key0>>40,k=key0>>32&255,d=key0>>24&255,x=key0>>16&255,y=key0>>8&255;
    int tag=key0>>2&63,e=key0&1,done=key0&2;
    if(a==99){
    for(int out=0;out<2;out++)for(int hit=2*e;hit<3;hit++){
     for(int i=0;i<=k+d-(hit>0);i++){
      R t=0;
      for(int y=0;y<=d;y++)t=max(t,temp[min(block,4)][e][0][hit][pos[k][y][d-y]+i]);
      B[key(i,99,0,0,0,out|done|(hit==2?2:0))]+=v*t;
     }
    }
    continue;
   }
   int b=d-a;
    for(int out=0;out<2;out++)for(int hit=2*e;hit<3;hit++){
     if(hit==2&&a<2&&b<2)continue;
     auto ker=k+d>=cut?temp[min(block,4)][e][0][hit]+pos[k][a][b]:L[e][out][hit]+ik[k][a][b];
     for(int i=0;i<=k+d-(hit>0);i++){
      R value=v*ker[i];
      if(value<=eps){skip+=value;continue;}
      int raw=k+d-i,c=min(cap,raw);
      int newhit=hit;
      if(c>=bump&&hit==0)newhit=1;
      if(c>=keep)newhit=2;
      if(hit==1&&c>=small){value*=2;newhit=0;}
      B[x==99||i>=blast||d>=burst?key(i,99,0,0,0,out|done|(hit==2?2:0)):key(i,c,x,y,3*tag+newhit,out|done|(hit==2?2:0))]+=value;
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
  if(z==cap){z+=l;l=0;}
  bool broad=x==99;
  if(broad){z=q-k;l=0;marked=z>=2;newer=z>0;alias=0;}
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
  if(broad)fee=64*z*(z-1)/4194304.L;
  R prob[80]={1};int count=0;
  auto add=[&](int r){R p=6*r/2048.L; ++count;for(int j=count;j>=0;j--)prob[j]=prob[j]*(1-p)+(j>0?prob[j-1]*p:0);};
  for(int j=0;j<z;j++)add(j<tracked?8:4);
  for(int j=0;j<l;j++)add(1);
  if(newer)add(16);
  base.m=base.s=0;
  for(int j=0;j<=count;j++){
   base.m+=prob[j]*(k>=kc||j>=rc?1:G[k][j]);
   base.s+=prob[j]*(k>=kc||j>=rc?1:hc?min(1.L,3*G[k][j+1]):F[k][j]);
  }
  if(e)terminal+=v*base.s*fee;
  else if(done)inner+=v*base.m;
  else direct+=v*base.m;
 }
 double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
 cout<<u<<" "<<q<<" "<<direct<<" "<<inner<<" "<<terminal<<" "<<skip<<" "<<large<<" "<<states<<" "<<peak<<" "<<sec<<endl;
}
int main(int argc,char**argv){cap=atoi(argv[1]);
 prepare();kc=atoi(argv[8]);rc=atoi(argv[9]);hc=atoi(argv[10]);init(false);setup();cut=atoi(argv[2]);bump=atoi(argv[3]);keep=atoi(argv[4]);small=atoi(argv[5]);blast=atoi(argv[6]);burst=atoi(argv[7]);coarse();cout<<setprecision(16);
 for(int n=0;n<T;n++){choose[n][0]=1;for(int k=1;k<=n;k++)choose[n][k]=choose[n-1][k-1]+choose[n-1][k];}
 int u,q;R w,eps;
 while(cin>>u>>q>>w>>eps){
  burst=atoi(argv[7])+(q>=26)+(q>=33)+(q>=47)*2;
  tilt=q<=13?2048:q<=19?1024:q<=25?768:q<=32?512:q<=44?384:256;
  run(u,q,w,eps);
 }
}
