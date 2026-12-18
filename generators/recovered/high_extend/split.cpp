#include <array>
#include <cassert>
#include <iostream>
#include <cmath>
#include <algorithm>
#include <iomanip>
using namespace std;
using R=long double;
#ifdef HIGH
constexpr int N=29;
#else
constexpr int N=29;
#endif
struct Cell { R m=0,s=0; Cell operator*(Cell p)const{return {m*p.m,s*p.s};} };
using State=Cell[N][N][N][N];
State kernel[6];
#ifndef HIGH
State A,B;
#endif
constexpr int T=99; Cell tail[T][T][T];
R C[N][N];
void advance(R *v,int n,R a,R b){
 if(n>=N-1)return;
 v[n+1]=v[n]*b;
 for(int j=n;j>0;j--)v[j]=v[j]*a+v[j-1]*b;
 v[0]*=a;
}
void tables(){
 for(int q=0;q<N;q++){C[q][0]=1;for(int k=1;k<=q;k++)C[q][k]=C[q-1][k-1]+C[q-1][k];}
 for(auto &tab:kernel){
  int n,r;cin>>n>>r;
  while(n--){
   R one,two,a,b,c,d,e,f;cin>>one>>two>>a>>b>>c>>d>>e>>f;
   one/=r;two/=r*r;a/=16*r;b/=16*r;c/=16*r;d/=16*r;e/=16*r;f/=16*r;
   R U[N]={1};
   for(int k=0;k<N;k++){
    R V[N];copy(U,U+k+1,V);
    for(int j=0;j+k<N;j++){
     if(j&&!(c||d))break;
     R Z[N];copy(V,V+k+j+1,Z);
     for(int l=0;l+j+k<N;l++){
      if(l&&!(e||f))break;
      for(int i=0;i<=k+j+l;i++){
       auto &z=tab[k][j][l][i];z.m+=one*Z[i];z.s+=two*Z[i];
      }
      advance(Z,k+j+l,e,f);
     }
     advance(V,k+j,c,d);
    }
    advance(U,k,a,b);
   }
  }
  // Without centered or early helpers nothing covers of the first two digits.
  for(int b=0;b<N;b++)fill_n(tab[0][0][b],N,Cell{});
  if(&tab<kernel+4)for(int a=0;a<N;a++)for(int b=0;a+b<N;b++)fill_n(tab[0][a][b],N,Cell{});
  cerr<<"channel ready"<<endl;
 }
 int n;cin>>n;
 while(n--){
  R a,b,u,v;cin>>a>>b>>u>>v;
#ifdef HIGH
  if(!u)continue;
#endif
  u/=1020;v/=1020*1020;
  for(int k=0;k<T;k++,u*=1-a/1020,v*=1-a/1020){
   R x=u,y=v;
   for(int z=0;k+z<T;z++,x*=1-b/(256*1020),y*=1-b/(256*1020)){
    R m=x,s=y;
    for(int l=0;k+z+l<T;l++,m*=1-b/(2048*1020),s*=1-b/(2048*1020)){
     auto &t=tail[k][z][l];t.m+=m;t.s+=s;
    }
   }
  }
 }
}

void add(Cell &t,Cell a,R x){t.m+=a.m*x;t.s+=a.s*x;}
void clearState(State &s,int q){
 for(int k=0;k<=q;k++)for(int r=0;r<=q-k;r++)for(int j=0;j<=q-k-r;j++)fill_n(s[k][r][j],q-k-r-j+1,Cell{});
}
#ifndef HIGH
using Rates=R[N][N];
Rates rates[N][N][N];
void makeRates(R p){
 for(int y=0;y<N;y++)for(int z=0;z<N-y;z++)for(int n=0;n<N-y-z;n++){
  auto &dest=rates[y][z][n];
  if(y+z+n==0){dest[0][0]=1;continue;}
  auto &src=y?rates[y-1][z][n]:z?rates[y][z-1][n]:rates[y][z][n-1];
  R first=y?0:z?1.L/2048:p,second=y?1.L/2048:z?1.L/2048:p;
  for(int a=0;a<=y+z+n;a++)for(int b=0;b<=y+z+n-a;b++){
   dest[a][b]=(a+b<y+z+n?src[a][b]:0)+(a?src[a-1][b]*first:0)+(b?src[a][b-1]*second:0);
  }
 }
}
int main(){
 tables();
 cout<<setprecision(15);int layer,q;R scale;
 R norm[3][N]={};
 while(cin>>layer>>q>>scale)norm[layer][q]=scale;
 for(layer=0;layer<3;layer++){
  int u=16<<layer;
  for(q=1;q<=28;q++){
   clearState(A,q);
   for(int k=0;k<=q;k++){
    R p=C[q][k]*powl(1.L/u,k)*powl(1-1.L/u,q-k);A[k][0][0][0]={p,p};
   }
   for(int j=0;j<11;j++){
    auto &K=kernel[j==0?0:j==1?1+layer:j<8?4:5];
    R rate=0;
    for(int t=max(7-layer,4*j);t<4*j+4;t++){
     long long L=1LL<<t;
     R p=((u*L+2048)/2049-L/2049)/(2.L*L*(u-1));
     rate=max(rate,p);
    }
    if(j>=3)rate=max(rate,1.L/4096);
    makeRates(rate);
    clearState(B,q);
    for(int k=0;k<=q;k++)for(int x=0;x<=q-k;x++)for(int y=0;y<=q-k-x;y++){
     int l=q-k-x-y;
     for(int z=0;z<=l;z++){
      Cell v=A[k][x][y][z];if(!v.m&&!v.s)continue;
      auto &p=rates[y][z][l-z];
      for(int a=0;a<=l;a++)for(int b=0;b<=l+y-a;b++)if(p[a][b]){
       for(int i=0;i<=k+a+b;i++){
        add(B[i][k+a+b-i][x][min(y,q-k-a-b-x)],v*K[k][a][b][i],p[a][b]);
       }
      }
     }
    }
    swap(A,B);
   }
   R m=0,s=0,price=0,zero=0;
   R zm=(1LL<<18)*4992LL*2160-(36*614407+512*36*82+512*4992*6*2);
   R c=39*135*powl(255,15)*16773*4002/powl(2,48)*(layer==0?25:layer==1?30:36)/zm/powl(2,48+layer)/(4*.78L);
   for(int k=0;k<=q;k++)for(int x=0;x<=q-k;x++)for(int y=0;y<=q-k-x;y++)for(int z=0;z<=q-k-x-y;z++){
    Cell t=A[k][x][y][z]*tail[k][z][q-k-x-y-z];
    m+=t.m;s+=t.s*c;if(!k)zero+=t.m;
    price+=min(t.s*c,t.m);
   }
   cout<<u<<' '<<q<<' '<<m*norm[layer][q]<<' '<<s*norm[layer][q]<<' '<<price*norm[layer][q]<<' '<<zero*norm[layer][q]<<endl;
  }
 }
 return 0;
}
#endif
