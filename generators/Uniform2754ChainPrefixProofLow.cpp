// Exact low-degree transition oracle for cross-checks. The Lean kernel independently checks the tables.
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <boost/multiprecision/cpp_int.hpp>
using namespace std;
using Z=boost::multiprecision::int256_t;
constexpr int D=7;
using Poly=array<Z,D>;
Poly totals[2][2][3][D][D][D];
Poly step(Poly p,int m,long long a,long long b){
    for(int j=m+1;j>0;j--)p[j]=p[j]*a+p[j-1]*b;
    p[0]*=a;return p;
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int q=stoi(argv[1]);assert(q>=0&&q<D);
 for(int block=0;block<6;block++){
   int radix=0;
   for(auto& U:totals)for(auto& V:U)for(auto& T:V)for(auto& A:T)for(auto& B:A)for(auto& P:B)P.fill(0);
   for(int flag=0;flag<=1;flag++)for(int mask=0;mask<(flag?16:1);mask+=1<<max(0,4-block))for(int o=0;o<2;o++){
     int L,r;cin>>L>>r;assert(cin&&(!radix||radix==r));radix=r;
     int h=2*__builtin_popcount(mask&3),l=2*__builtin_popcount(mask>>2);
     auto& X=totals[mask&1][o][mask?2:flag];
     while(L--){
       long long one,two,a,b,c,d,e,f;cin>>one>>two>>a>>b>>c>>d>>e>>f;
       Poly A{}; A[0]=Z(one)*(mask?16:64);
       int m=0;
       for(int j=0;j<4;j++)if(mask>>j&1){
         long long drop,keep;cin>>drop>>keep;
         A=step(A,m++,drop*64*r,keep*64*r);
       }
       if(!one)continue;
       for(int k=0;k+h+l<=q;k++){
         Poly B=A;
         for(int x=h;k+x+l<=q;x++){
           if(x>h&&!(c||d))break;
           Poly C=B;
           for(int y=l;k+x+y<=q;y++){
             if(y>l&&!(e||f))break;
             long long fact=1;
             for(int z=0;z<h;z++)fact*=x-z;
             for(int z=0;z<l;z++)fact*=y-z;
             int last=k+x+y-m;
             for(int s=0;s<=last;s++)X[k][x][y][s]+=fact*C[s];
             if(k+x+y<q)C=step(C,last,e,f);
           }
           if(k+x+l<q)B=step(B,k+m+x-h,c,d);
         }
         if(k+h+l<q)A=step(A,k+m,a,b);
       }
     }
   }
   for(int k=0;k<=q;k++)for(int x=0;k+x<=q;x++)for(int y=0;k+x+y<=q;y++)
   for(int i=0;i<2;i++)for(int o=0;o<2;o++)for(int t=0;t<3;t++){
     cout<<block<<' '<<radix<<' '<<k<<' '<<x<<' '<<y<<' '<<i<<' '<<o<<' '<<t;
     for(int s=0;s<=k+x+y;s++){
        auto& Y=totals[i][o];
        Z v=Y[t][k][x][y][s];
        if(t==1){v-=Y[0][k][x][y][s];assert(v%2==0);v/=2;}
        assert(v>=0);cout<<' '<<v;
     }
     cout<<'\n';
   }
 }
 string extra;assert(!(cin>>extra));
}
