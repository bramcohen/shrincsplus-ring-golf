// Ordered assignments at the first post-cover cut. Indices are centers, A+B+C fresh,
// D total, B marker reuses, C marker reuses, then D marker reuses at final contraction.
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iomanip>
#include <vector>
#include <string>
using namespace std;
struct Rec {uint64_t index; double value;};
static_assert(sizeof(Rec)==16);
struct Term {int i,j,l; double w;};
constexpr int N=30;
double z[N][N][N][11][11],fall[100][N],pow2[N];
vector<Term> poly[4][8][11];
int main(int argc,char **argv){
 assert(argc==2);
 for(int h=0;h<N;h++){
  pow2[h]=ldexp(1.,-11*h);
  fall[h][0]=1;
  for(int l=1;l<=h;l++)fall[h][l]=fall[h][l-1]*(h+1-l);
 }
 int lag,minj,m;
 for(int h=N;h<100;h++){fall[h][0]=1;for(int j=1;j<N;j++)fall[h][j]=fall[h][j-1]*(h-j+1);}
 Term t;
 ifstream coeff(argv[1]);
 while(coeff>>lag>>minj>>m>>t.i>>t.j>>t.l>>t.w)poly[lag][minj][m].push_back(t);
 string file;
 int count;
 cout<<setprecision(17);
 while(cin>>file>>count){
  fill_n((double*)z,sizeof(z)/sizeof(double),0.);
  ifstream f(file,ios::binary);assert(f);
  Rec row;int n=0;
  while(f.read((char*)&row,sizeof(row))){
   int a=row.index;
   int d=a%N;a/=N;int c=a%N;a/=N;int b=a%N;a/=N;int x=a%N;int k=a/N;
   assert(k+x+b+c+d<N&&k>=0&&isfinite(row.value)&&row.value>=0);
   for(int i=0;i<=min(10,b);i++)for(int j=0;j<=min(10-i,c);j++)
    z[k][x+b+c-i-j][d][i][j]+=row.value*fall[b][i]*fall[c][j];
   n++;
  }
  assert(n&&f.eof()&&f.gcount()==0);
  while(count--){
   int u,q,k,depth;double p;
   cin>>depth>>u>>q>>k>>m>>minj>>p;assert(cin);
   lag=(4-depth%4)%4;
   int L=29-k-m;
   double result=0;
   for(int h=0;h<=L;h++){
    double coeff;cin>>coeff;assert(cin&&coeff>=0);
    if(!coeff)continue;
    auto& w=z[k][h];
    double v=0;
    for(int d=0;d<=L-h;d++){
     double b=0;
     for(auto &term:poly[lag][minj][m])
      b+=w[d+term.l][term.i][term.j]*fall[d+term.l][term.l]*term.w;
     v+=fall[q-28+L-h][d]*pow2[d]*b;
    }
    result+=coeff*pow(p,m+h)*v;
   }
   assert(isfinite(result));
   cout<<result<<'\n';
  }
 }
}
