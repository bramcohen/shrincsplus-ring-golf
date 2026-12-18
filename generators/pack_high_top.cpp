#include <array>
#include <cassert>
#include <cmath>
#include <iomanip>
#include <iostream>
using namespace std;
using R=long double;
constexpr int Q=80;
R g[3][5],law[5][29][29],C[Q][Q],out[Q][11][Q];
int main(int argc,char**argv){
 int q=atoi(argv[1]);cout<<setprecision(17);
 for(int i=0;i<Q;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
 for(int t=2;t<=4;t++)for(int c=0;c<=28;c++)for(int i=0;i<=c;i++)cin>>law[t][c][i];
 for(int z=0;z<3;z++)for(int t=2;t<=4;t++)cin>>g[z][t];
 assert(cin);
 for(int z=0;z<3;z++)for(int t=2;t<=4;t++){
  int u=16<<z;if(argc==3&&atoi(argv[2])!=u)continue;
  fill_n((R*)out,sizeof(out)/sizeof(R),0.L);
  R p=ldexp(1.L,t-4);
  for(int c=0;c<=28;c++){
   R A=C[q][c]*powl(1.L/u,c)*powl(1-1.L/u,q-c);
   for(int i=0;i<=c;i++){
    R B=A*law[t][c][i];if(!B)continue;
    for(int k=0;k<=i+1;k++){
     R mass=B*C[i+1][k]*powl(p,k)*powl(1-p,i+1-k);
     if(!mass)continue;
     for(int early=0;early<=1;early++){
      int x=early?c-i:0;
      R a[Q]={1},b[Q]={1};
      int na=q-c+x,nb=c+1-k-x;
      for(int r=0;r<na;r++)for(int s=r+1;s>=1;--s)a[s]+=a[s-1]*s*g[z][t]*(r<q-c?1:4)/2048;
      for(int r=0;r<nb;r++)for(int s=r+1;s>=1;--s)b[s]+=b[s-1]*s*g[z][t]/512;
      for(int m=3;m<=10&&m<=na;m++)if((m+t>=13)==early)
       for(int h=0;h<=na-m;h++)for(int r=0;r<=nb;r++)out[k][m][h+r]+=mass*a[h+m]*C[h+r][r]*b[r];
     }
    }
   }
  }
  for(int m=3;m<=10;m++)for(int k=0;k<=q+1-m;k++){
   cout<<t<<" "<<u<<" "<<q<<" "<<k<<" 0 "<<m;
   for(int f=0;f<=q+1-m-k;f++)cout<<" "<<out[k][m][f];
   cout<<"\n";
  }
 }
}
