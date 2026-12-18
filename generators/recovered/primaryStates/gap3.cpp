// Count side trails by number of distinct first appearances and repeated marks.
// Diagnostic only. Use long double to avoid cancellation in the convolution.
#include <array>
#include <vector>
#include <cstdio>
#include <algorithm>
using namespace std;
constexpr int N=2048, D=28, H=2;
struct Poly { long double a[H+1][D+1]{}; };
struct Mark {int l,j;long double p,e;};
struct Node {int t;Poly p;};
vector<Mark> incoming[N];
vector<Poly> side(int gap,int g,long double x){
 vector<vector<Node>> v(N);
 vector<Poly> P(N);
 P[0].a[0][0]=1;
 for(int b=1;b<N;b++){
  vector<Poly> raw(b);
  for(auto m:incoming[b]){
   for(int r=max(0,m.l-gap);r<b;r++){
    const Poly *p=&P[0];
    if(r){
     auto &a=v[r];
     auto i=lower_bound(a.begin(),a.end(),m.l-gap,[](const Node &u,int k){return u.t<k;});
     if(i==a.begin())continue;
     p=&prev(i)->p;
    }
    auto &o=raw[r];
    auto bonus=1+x*min(1.L,((long double)(g+1)+(m.j==0?1.L:.5L)*(2*g+1))/(2048>>m.j));
    for(int h=0;h<=H;h++)for(int d=0;d<=D;d++){
     auto z=p->a[h][d]*bonus;
     if(d<D)o.a[h][d+1]+=z*m.e;
     if(m.j==10&&h<H)o.a[h+1][d]+=z*m.p;
    }
   }
  }
  for(int r=0;r<b;r++){
   bool used=false;
   for(int h=0;h<=H;h++)for(int d=0;d<=D;d++){
    auto z=raw[r].a[h][d];used|=z!=0;
    P[b].a[h][d]+=z;
   }
   if(used)v[b].push_back({r,P[b]});
  }
 }
 return P;
}
int main(){
 for(int j=0;j<11;j++) for(int k=0;k<=(1<<j);k++){
   int u=1024>>j,b=(2*k+1)*u;
   int f=min(k,1024-k);
   long double prior=j==10&&f<512?1.L/(2LL<<(f?32-__builtin_clz(f):0)):0;
   long double cap=24;
   long double edge=j<10&&(k==0||k==(1<<j))?max(1.L,cap/u):1.L;
   if(b<N)incoming[b].push_back({max(0,(2*k-1)*u),j,min(prior,1.L/cap),edge});
 }
 for(long double x:{1.L,4.L,12.L,32.L}){
 for(int g=1;g<=D;g++){
  auto L=side(g-1,g,x),R=side(g,g,x);
  Poly z;
  for(int y=0;y<=N-g;y++)for(int h=0;h<=H;h++)for(int f=0;f+h<=H;f++)
   for(int i=0;i<=D;i++)for(int t=0;i+t<=D;t++)
    z.a[h+f][i+t]+=L[y].a[h][i]*R[N-g-y].a[f][t];
  for(int h=0;h<=H;h++)for(int d=0;d<=D;d++)
   printf("%.0Lf %d %d %d %.17Lg\n",x,g,h,d,z.a[h][d]);
  fflush(stdout);
  }
 }
}
