#include <cassert>
#include <cmath>
#include <cstdio>
#include <algorithm>
constexpr int N=79;
using Row=double[N];
using Layers=Row[N][N];
static Layers raw[2][16];
struct Atom{double c,d,a,b,w[16];};
int main(){
  Atom x;
  int mode;
  while(fread(&mode,sizeof(int),1,stdin)){
    assert(mode==0||mode==1);
    int count;assert(fread(&count,sizeof(int),1,stdin));
    for(int r=0;r<count;r++){
      assert(fread(&x,sizeof(x),1,stdin));
      int active[16],l=0;
      for(int i=0;i<16;i++)if(x.w[i])active[l++]=i;
      assert(l);
      Row first={1};
      for(int k=0;k<N;k++){
        Row z;std::copy(first,first+k+1,z);
        for(int n=0;n<N-k;n++){
          int end=k+n;
          for(int t=0;t<l;t++){
            auto m=active[t];auto dest=raw[mode][m][k][n];double w=x.w[m];
            for(int j=0;j<=end;j++)dest[j]+=w*z[j];
          }
          if(end+1>=N)break;
          double a=x.a/(n+1),b=x.b/(n+1);
          z[end+1]=b*z[end];
          for(int j=end;j>=1;j--)z[j]=a*z[j]+b*z[j-1];
          z[0]*=a;
        }
        if(k+1<N){
          first[k+1]=first[k]*x.d;
          for(int j=k;j>=1;j--)first[j]=first[j]*x.c+first[j-1]*x.d;
          first[0]*=x.c;
        }
      }
    }
  }
  assert(feof(stdin));
  double err=0;
  for(int k=0;k<N;k++)for(int n=0;n<N-k;n++){
    double norm=std::pow(6.,n)/std::tgamma(n+1),total=0;
    for(int m=0;m<16;m++)for(int i=0;i<=k+n;i++){
      double &a=raw[0][m][k][n][i],&b=raw[1][m][k][n][i];
      if(!n||!(m&7))b=a;
      a-=b;
      err=std::max({err,-a/norm,-b/norm});
      a=std::max(a,0.);b=std::max(b,0.);
      if(!n&&!k)b=(m==15);
      total+=a+b;
    }
    err=std::max(err,std::abs(total/norm-1));
  }
  fprintf(stderr,"rank max scaled residual %.8g\n",err);
  assert(err<1e-9);
  assert(fwrite(raw,sizeof(raw),1,stdout));
}
