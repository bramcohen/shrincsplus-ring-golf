#include <algorithm>
#ifdef NDEBUG
#error assertions required for input checking
#endif
#include <cstdlib>
#include <cstdio>
#include <cmath>
#include <cassert>
#include <vector>
#include <string>
using namespace std;
constexpr int N=31;
using R=double;
// Consecutive last coordinates, ordered by the first four.
int H,B[N+6][6];
struct Grid{
 vector<R> data;
 void init(int dimension){data.resize(B[H+dimension][dimension]);}
 R* row(int k,int a,int u,int v){
  int n=H-k,m=n-a,r=m-u;
  assert(r>=v);
  return data.data()+(B[H+5][5]-B[n+5][5]+B[n+4][4]-B[m+4][4]
    +B[m+3][3]-B[r+3][3]+B[r+2][2]-B[r-v+2][2]);
 }
} T,P,U,X;
R W[2][16][N][N][N],C[N][N],F[N],tmp[N][N][N],Y[N][N][N];
struct Mon{int j,l,e; R w;};
vector<Mon> slot[4][N], M[16][N],Z[16][N];
template<typename T>void read(T& x){assert(fread(&x,sizeof(x),1,stdin)==1);}
void tables(){
 for(int i=0;i<4;i++)for(int a=0;a<=H;a++){
  auto& v=slot[i][a];v.clear();int n;read(n);
  while(n--){Mon x;read(x.j);read(x.l);read(x.e);int pad;read(pad);read(x.w);if(x.j+a<=H&&x.w)v.push_back(x);}
 }
 for(int a=0;a<=H;a++){
  M[0][a]={{0,0,0,1}};
  for(int m=1;m<16;m++){
   int i=31-__builtin_clz(m);auto& v=M[m][a];v.clear();
   for(auto p:M[m^(1<<i)][a])for(auto z:slot[i][a+p.j])
    tmp[p.j+z.j][p.l+z.l][p.e+z.e]+=p.w*z.w;
   for(int j=0;j<=H-a;j++)for(int l=0;l<=j;l++)for(int e=0;e<=j;e++){
    R& x=tmp[j][l][e];if(x)v.push_back({j,l,e,x});x=0;
   }
  }
 }
}
int main(int argc,char**argv){
 H=atoi(argv[1])+1;
 string tag=argc>=3?argv[2]:"wings_fast";
 assert(H>=1&&H<N);
 for(int i=0;i<N+6;i++){
  B[i][0]=1;
  for(int j=1;j<=min(5,i);j++)B[i][j]=B[i-1][j]+B[i-1][j-1];
 }
 Grid A0,A1;A0.init(5);A1.init(5); T.init(5);P.init(5);U.init(5);X.init(4);
 bool legacy=argc<4;
 int D=legacy?30:N;
 assert(H<D);
 string stem=legacy?"":argv[3];
 auto source=[&](string name){
  FILE* f=legacy?stdin:fopen((stem+name+".bin").c_str(),"rb");
  assert(f);return f;
 };
 FILE* input=source("terminal");
 for(int i=0;i<N;i++){
  F[i]=i?F[i-1]*i:1;
  C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];
  if(i<D)for(int h=0;h<D;h++){
   R w;assert(fread(&w,sizeof(R),1,input)==1);
   if(i+h<=H)T.row(i,0,h,0)[0]=w;
  }
 }
 for(int b=32;b>=4;b-=4){
  if(!legacy)fclose(input);
  input=source(to_string(b));
  for(auto &v:W)for(auto &m:v)for(int k=0;k<D;k++)for(int a=0;a<D;a++)
   assert(fread(m[k][a],sizeof(R),D,input)==size_t(D));
  for(int group=0;group<3;group++){
   tables();swap(M,Z);tables();
   int lo=group==0?0:group==1?6:13,hi=min(H,group==0?5:group==1?12:H);
   for(int deg=0;deg<2;deg++){auto &readT=deg?A0:T;
   fill(U.data.begin(),U.data.end(),0.);
   // Contract labels in the previous third and fourth windows together, after discounting the latter.
   for(int h=lo;h<=hi;h++)for(int u=0;u<=h;u++)for(int d=0;d<=h-u;d++){
    int c=h-u-d;
    R phi[N]={};
    for(int r=0;r<=c;r++)for(int s=0;s<=d;s++)phi[r+s]+=C[c][r]*C[d][s]*pow(1./3,s);
    for(int i=0;i<=H-h;i++)for(int a=0;a<=H-h-i;a++){
     R z=readT.row(i,a,u,c)[d];if(!z)continue;
     for(int j=0;j<=u;j++)for(int l=0;l<=c+d;l++)
      U.row(i,j+l,a,u-j)[c+d-l]+=z*F[j+l]*C[u][j]*phi[l];
    }
   }
   for(int a=0;a<=H;a++){
    int n=H-a,L=min(hi,n);
    for(int l=0;l<=L;l++){
     // h = l+r+y+z. Small groups cannot reach large y+z.
     int xmax=b==32?0:n-l, yz=hi-l;
     R rate[N];for(int r=0;r<=min(a,yz);r++)rate[r]=ldexp(1.,-(b==32?8:9)*r);
     for(int i=0;i<=a;i++)for(int x=0;x<=xmax;x++)for(int y=0;y<=min(yz,n-l-x);y++){
      R* out=X.row(0,i,x,y);
      int len=b>=28?1:min(yz,n-l-x)-y+1;
      fill_n(out,len,0.);
      for(int r=0;r<=min(a-i,yz-y);r++){
       R* src=U.row(i,l+r,x,y);
       R f=C[a-i][r],g=rate[r];
       for(int z=0;z<len;z++)out[z]+=src[z]*f*g;
      }
     }
     for(int m=0;m<16;m++){
      int order=deg+__builtin_popcount(unsigned(m)>>min(4,max(0,atoi(argv[4])-b)));
      if(order>=2)continue;
      auto &dest=order?A1:P;
      for(int variant=0;variant<2;variant++){auto& A=(variant?M:Z)[m][a];
      static vector<Mon> use;
      use.clear();for(auto z:A)if(z.l==l)use.push_back(z);
      int low=use.empty()?N:use.front().j;
      if(low>n)continue;
      for(int k=0;k<=a;k++){
       int count=0,active[N];
       for(int i=0;i<=a;i++)if(W[variant][m][k][a-k][i])active[count++]=i;
       if(!count)continue;
       for(int x=0;x<=min(xmax,n-low);x++)for(int y=0;y<=min(yz,n-low-x);y++){
        R* out=Y[x][y];
        int len=b>=28?1:min(yz,n-low-x)-y+1;
        fill_n(out,len,0.);
        for(int ii=0;ii<count;ii++){
         int i=active[ii]; R w=W[variant][m][k][a-k][i];
         R* src=X.row(0,i,x,y);
         for(int z=0;z<len;z++)out[z]+=w*src[z];
        }
       }
       for(auto v:use){
        int t=n-v.j;
        for(int x=0;x<=min(xmax,t);x++)for(int y=0;y<=min(yz,t-x);y++){
         R* dst=dest.row(k,a-k+v.e,v.j-v.e+x+(b==32?y:0),b==32?0:y);
         for(int z=0;z<=(b>=28?0:min(yz,t-x)-y);z++)dst[z]+=Y[x][y][z]*v.w;
        }
       }
      }
     }
    }
   }
  }
  }}swap(T,P);swap(A0,A1);for(int d0=0;d0<2;d0++){auto &src=d0?A0:T;auto &clr=d0?A1:P;string file=tag+to_string(d0)+"z"+argv[1]+"_"+to_string(b)+".bin";
  FILE* f=fopen(file.c_str(),"wb");assert(f);R total=0;
  for(int k=0;k<=H;k++)for(int a=0;a<=H-k;a++)for(int u=0;u<=H-k-a;u++)for(int v=0;v<=H-k-a-u;v++)for(int d=0;d<=H-k-a-u-v;d++){
   clr.row(k,a,u,v)[d]=0;R w=src.row(k,a,u,v)[d];if(!w)continue;assert(isfinite(w)&&w>0);
   long long radix=legacy?30:H+1,idx=(((k*radix+a)*radix+u)*radix+v)*radix+d;fwrite(&idx,8,1,f);fwrite(&w,8,1,f);
   if(k==1){int n=a+u+v+d;total+=w*C[H-1][n]*F[n]*ldexp(1.,-11*n);}
  }
  assert(!ferror(f));assert(fclose(f)==0);printf("%d %d %.11g\n",H-1,b,total);fflush(stdout);}
 }
 if(!legacy)fclose(input);
 assert(getchar()==EOF);
}

