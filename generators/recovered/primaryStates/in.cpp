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
R K[6][2][2][3][160000],C[Q][Q],g[3][45];
int ik[N][N][N],ix[N][N][N][N];
#include "pack_high_k.inc"
unordered_map<long long,R> counts[4];R S[4][2][2][160000]={},prices[45][N][N][N]={},newcost[45]={};
void refresh(){
 ifstream cin("/tmp/primaryStates/partial.dat");
 for(int stop=0;stop<4;stop++)for(int mask=0;mask<(2<<stop);mask++){
  int n,r;cin>>n>>r;assert(cin);
  int h=2*__builtin_popcount(mask&3),l=2*__builtin_popcount(mask>>2);
  auto &tab=S[3-stop][mask&1][!!mask];
  while(n--){
   R one,a,b,c,d,e,f;cin>>one>>a>>b>>c>>d>>e>>f;
   one/=r;if(mask)one/=4;a/=16*r;b/=16*r;c/=16*r;d/=16*r;e/=16*r;f/=16*r;
   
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

 ifstream data("/tmp/primaryStates/costs.dat");
 int t,q,k,r;R a;while(data>>t>>q>>k>>r>>a)prices[t][q][k][r]=a;
}
using Coh=array<R,27>;
struct Grid{Coh a[2][36000];};
Grid T[2];
struct Activation{ R p[29][29]={}; };
int code(int k,int x,int y,int z,int tag){return ((((k*32+x)*32+y)*32+z)*27+tag);}
int policy,earlyPool; long long pooled,pooledTerms; long long rows,terms,calls; bool wildEnd=false; R eps=1e-57L;
R cost[4][31][11][Q];
void charge(int q,int lag,int k,int x,int y,int z,int tag,R mass,int j){
 if(!wildEnd)return;bool aligned=lag==0;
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
  if(wildEnd){add(z,j==8?8:16,j==8?8:16,j==8?8:16,true);}else if(j==8){
  add(z,max(prior,2<<tz),min(prior,2<<tz),2,true);
  add(y,2<<ty,2,2,yc);add(x,8,8,8,xc);
  }else{
  add(z,8,8,8,true);
  add(y,j==9?8:16,j==9?8:16,j==9?8:16,yc);add(x,16,16,16,xc);
  }
  R factor=mass*(aligned&&tx==2?2:1);
  for(int m=lo;m<=hi;m++){
   R* d=cost[lag][k][m];
   for(int i=0;i<=r-m;i++){
    R a=factor*u[m+i];for(int b=0;b<=h;b++)d[i+b]+=a*C[i+b][i]*v[b];
   }
  }
 }
}
void price(int layer,int q){
 fill_n(newcost,45,0.L);int u=16<<layer,lim=min(q,L);
 auto *A=T,*B=T+1;
 fill_n(reinterpret_cast<R*>(A),sizeof(Grid)/sizeof(R),0.L);
 for(int k=0;k<=lim;k++)A->a[0][ix[k][0][0][0]][0]=C[q][k]*powl(1.L/u,k)*powl(1-1.L/u,q-k);
 static R lost[2][N][N][N]={};fill_n((R*)lost,2*N*N*N,0.L); pooled=pooledTerms=rows=terms=calls=0;for(int j=0;j<11;j++){
  R skipped=0;
  int block=j==0?0:j==1?1+layer:j>=8?5:4;
  fill_n(reinterpret_cast<R*>(B),sizeof(Grid)/sizeof(R),0.L);
  fill_n((R*)cost,sizeof(cost)/sizeof(R),0.L);
  unordered_map<int,Activation> rates;
  unordered_map<int,R> post[4];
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
     R v=row[tag];if(!v)continue;R fee=v;int cut=0;R top=(q-k+min(6,(x+y+z)*3))/64.L;while(cut<=q-k&&fee>=eps){fee*=top/(cut+1);cut++;}if(cut<=q-k)lost[e][k][x+y+z][cut]+=v;if(!cut)continue;rows++;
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
      for(int i=0;i<z;i++){R r=(i?1:1<<tz)/2048.L;add(r,1.L/2048);}
      for(int i=0;i<y;i++){R r=(i?1:1<<ty)/2048.L;add(!i&&ty==2?r:0,r);}
     }
     R omit=v;
     R mu=16*(2*l*rate+(2*z+(ty==2?2:1)*y+12)/2048.L);
     for(int r=0;r<=lim-k-x;r++){
      if(r>=cut)break;
      omit*=mu/(r+1);
      int rem=min(y,lim-k-x-r),mrg=min(y+z,q-k-x-r);
      for(int a=0;a<=r;a++){
       R value=v*w[a][r-a];if(!value)continue;
       int ab=r*32+a;
       terms++; normal[(ab*32+rem)*9+tx+3*(rem?ty:0)]+=value;
       if(j>=8)hold[(ab*32+mrg)*27+tx+(mrg?3*ty+9*tz:0)]+=value;
      }
     }
    }
   }
   for(auto [key,mass]:normal){ calls++;
    int tag=key%9,y=key/9%32,ab=key/288,a=ab%32,r=ab/32;
    int pos=ik[k][a][r-a];
    for(int out=0;out<2;out++)for(int hit=2*e;hit<3;hit++){
     auto p=K[block][e][out][hit]+pos;
     for(int i=0;i<=k+r-(hit>0);i++)if(p[i]>0)
      B->a[out][ix[i][k+r-i][x][y]][(earlyPool==1 ? 3*tag+(hit?2:0) :
        earlyPool==2 ? 3*tag+(k+r>i ? 2 : 0) :
        earlyPool==3 ? 3*(tag%3)+9*(y?2:0)+hit :
        earlyPool==4 ? 3*(tag%3)+9*(y?(tag/3?2:0):0)+hit :
        earlyPool==5 ? 3*(x?2:0)+9*(y?2:0)+hit : 3*tag+hit)]+=mass*p[i];
    }
   }
   for(auto [key,mass]:hold){
    int tag=key%27,z=key/27%32,ab=key/(27*32),a=ab%32,r=ab/32;

    int pos=ik[k][a][r-a];
    for(int lag=0;lag<=3;lag++)for(int special=0;special<2;special++){
      R* p=S[lag][e][special]+pos;
      for(int i=0;i<=k+r;i++)if(p[i]>0){
        // k' = i, x' = k+r-i, y' = x and merged z' = z.
        // tag = tx + (ty+3*tz)*3, with ty/tz already merged if empty.
        int after=k+r-i;
        long long key=((((i*32+after)*32+x)*32+z)*27+tag)*2+(after?special:0);
        counts[lag][key]+=mass*p[i];
      }
    }
   }
  }
  if(j>=8)for(int lag=0;lag<=3;lag++){
    for(auto [key0,amount]:counts[lag]) { long long index=key0;
      int tag=index%54;index/=54;
      int z=index%32;index/=32;int y=index%32;index/=32;int x=index%32;index/=32;
      cout<<policy<<" "<<4*j+4-lag<<" "<<index<<" "<<x<<" "<<y<<" "<<z<<" "<<tag<<" "<<amount<<"\n";
    }
    counts[lag].clear();
  }
  wildEnd=true;
  R next[2][N][N]={};
  for(int k=0;k<=lim;k++)for(int recent=0;recent<=q-k;recent++){
   R w[N][N]={};w[0][0]=1;
   for(int n=0;n<q-k;n++){
    R v=n<recent?(n<2?4:1)/2048.L:rate;
    for(int a=n+1;a>=0;a--)for(int l=n+1-a;l>=0;l--){
     if(a)w[a][l]+=w[a-1][l]*v;
     if(l)w[a][l]+=w[a][l-1]*v;
    }
   }
   for(int e=0;e<2;e++){R source=0;bool first=true;
    for(int r=0;r<=q-k;r++){source+=lost[e][k][recent][r];lost[e][k][recent][r]=0;if(!source)continue;if(first){pooled++;first=false;}for(int a=0;a<=r;a++){
     R mass=source*w[a][r-a];
     if(!mass)continue; pooledTerms++;int pos=ik[k][a][r-a];
     for(int out=0;out<2;out++)for(int hit=2*e;hit<3;hit++){
      auto p=K[block][e][out][hit]+pos;
      for(int i=0;i<=k+r-(hit>0);i++)if(p[i]>0)next[out][i][min(q-k,recent+r)+k-i]+=mass*p[i];
     }
     if(j>=8)for(int lag=0;lag<=3;lag++){
       int t=4*j+4-lag;
       for(int index=0;index<2;index++){auto h=S[lag][e][index]+pos;
       for(int i=0;i<=k+r;i++)if(h[i]>0)
         newcost[t]+=mass*h[i]*prices[t][q][i][min(q-k,recent+r)+k-i];
       }
     }
    }}
   }
  }
  for(int i=0;i<=q;i++)for(int d=0;d<=q-i;d++){
   for(int e=0;e<2;e++)lost[e][i][d][0]=next[e][i][d];
  }

  if(j==10) {
    cerr<<setprecision(17)<<policy<<" "<<rows<<" "<<terms<<" "<<calls<<" "<<pooled<<" "<<pooledTerms;
    for(int t=33;t<=44;t++)cerr<<" "<<newcost[t];
    cerr<<endl;
  }
  swap(A,B);
 }
}
int main(int argc,char**argv){
 int n=0;
 for(int k=0;k<=L;k++)for(int x=0;x<=L-k;x++)for(int y=0;y<=L-k-x;y++)for(int z=0;z<=L-k-x-y;z++)ix[k][x][y][z]=n++;
 assert(n<=36000);int pos=0;for(int k=0;k<N;k++)for(int a=0;a+k<N;a++)for(int b=0;b+a+k<N;b++){ik[k][a][b]=pos;pos+=1+k+a+b;}assert(pos<=160000);
 for(int i=0;i<Q;i++){C[i][0]=1;for(int h=1;h<=i;h++)C[i][h]=C[i-1][h-1]+C[i-1][h];}
 ifstream in("rates.dat");for(auto &s:g)for(int j=1;j<=36;j++)in>>s[j];
 assert(in);tables();refresh();cout<<setprecision(17);

 int q,layer;
 while(cin>>layer>>q>>eps>>policy>>earlyPool){
   price(layer,q);
   cout.flush();
 }
}
