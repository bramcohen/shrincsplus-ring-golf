#include <cstdlib>
#include <cstdio>
#include <cmath>
#include <cassert>
#include <vector>
#include <string>
using namespace std;
constexpr int N=30;
using R=double;
using Grid=R[N][N][N][N];
Grid t0[N],t1[N],U[N];
R W[2][16][N][N][N],C[N][N],F[N],tmp[N][N][N],X[N][N][N][N],Y[N][N][N];
struct Mon{int j,l,e; R w;};
vector<Mon> slot[4][N], M[16][N],Z[16][N];
int H;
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
 Grid *T=t0,*P=t1;
 for(int i=0;i<N;i++){
  F[i]=i?F[i-1]*i:1;
  C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];
  for(int h=0;h<N;h++)read(T[i][0][h][0][0]);
 }
 for(int b=32;b>=4;b-=4){
  read(W);
  for(int group=0;group<3;group++){
   tables();swap(M,Z);tables();
   int lo=group==0?0:group==1?6:13,hi=min(H,group==0?5:group==1?12:29);
   for(int i=0;i<=H;i++)for(int l=0;l<=H-i;l++)for(int a=0;a<=H-i-l;a++)for(int u=0;u<=H-i-l-a;u++)
    for(int v=0;v<=H-i-l-a-u;v++)U[i][l][a][u][v]=0;
   // Contract labels in the previous third and fourth windows together, after discounting the latter.
   for(int h=lo;h<=hi;h++)for(int u=0;u<=h;u++)for(int d=0;d<=h-u;d++){
    int c=h-u-d;
    R phi[N]={};
    for(int r=0;r<=c;r++)for(int s=0;s<=d;s++)phi[r+s]+=C[c][r]*C[d][s]*pow(1./3,s);
    for(int i=0;i<=H-h;i++)for(int a=0;a<=H-h-i;a++){
     R z=T[i][a][u][c][d];if(!z)continue;
     for(int j=0;j<=u;j++)for(int l=0;l<=c+d;l++)
      U[i][j+l][a][u-j][c+d-l]+=z*F[j+l]*C[u][j]*phi[l];
    }
   }
   for(int a=0;a<=H;a++){
    int n=H-a,L=min(hi,n);
    for(int l=0;l<=L;l++){for(int i=0;i<=a;i++)for(int x=0;x<=n-l;x++)for(int y=0;y<=n-l-x;y++)
     for(int z=0;z<=n-l-x-y;z++){
      R val=0;
      for(int r=0;r<=min(a-i,hi-l);r++)val+=U[i][l+r][x][y][z]*C[a-i][r]*ldexp(1.,-(b==32?8:9)*r);
      X[i][x][y][z]=val;
     }
     for(int m=0;m<16;m++){
      for(int variant=0;variant<2;variant++){auto& A=(variant?M:Z)[m][a];
      int low=N;for(auto z:A)if(z.l==l){low=z.j;break;}
      if(low>n)continue;
      for(int k=0;k<=a;k++){
       bool any=false;
       for(int i=0;i<=a;i++)if(W[variant][m][k][a-k][i])any=true;
       if(!any)continue;
       for(int x=0;x<=n-low;x++)for(int y=0;y<=n-low-x;y++)for(int z=0;z<=n-low-x-y;z++){
        R r=0;
        for(int i=0;i<=a;i++)r+=W[variant][m][k][a-k][i]*X[i][x][y][z];
        Y[x][y][z]=r;
       }
       for(auto v:A)if(v.l==l){
        int t=n-v.j;
        for(int x=0;x<=t;x++)for(int y=0;y<=t-x;y++){
         R* dst=P[k][a-k+v.e][v.j-v.e+x+(b==32?y:0)][b==32?0:y];
         for(int z=0;z<=t-x-y;z++)dst[z]+=Y[x][y][z]*v.w;
        }
       }
      }
     }
    }
   }
  }
  }swap(T,P);string file=tag+argv[1]+"_"+to_string(b)+".bin";
  FILE* f=fopen(file.c_str(),"wb");assert(f);R total=0;
  for(int k=0;k<=H;k++)for(int a=0;a<=H-k;a++)for(int u=0;u<=H-k-a;u++)for(int v=0;v<=H-k-a-u;v++)for(int d=0;d<=H-k-a-u-v;d++){
   P[k][a][u][v][d]=0;R w=T[k][a][u][v][d];if(!w)continue;assert(isfinite(w)&&w>0);
   long long idx=(((k*N+a)*N+u)*N+v)*N+d;fwrite(&idx,8,1,f);fwrite(&w,8,1,f);
   if(k==1){int n=a+u+v+d;total+=w*C[H-1][n]*F[n]*ldexp(1.,-11*n);}
  }
  fclose(f);printf("%d %d %.11g\n",H-1,b,total);fflush(stdout);
 }
 assert(getchar()==EOF);
}

