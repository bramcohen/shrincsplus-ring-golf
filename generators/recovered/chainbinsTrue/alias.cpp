#include <cfenv>
#pragma STDC FENV_ACCESS ON
// Gap certificate. Arguments: per-new-role lambda, start, reuse count, tilt, length, horizon, optional first generation.
// Each realized timed role is charged lambda or an alias term. See u34_gap.md.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <cassert>
using namespace std;
using R=double;
constexpr int N=2048, W=2049;
struct Interval {int a,b,lo,hi,j; R prior,edge;int flag;};
struct Arc{int parent,vertex,marker;};
int main(int argc,char**argv){
 assert(!fesetround(FE_UPWARD));int num=atoi(argv[1]); R p=num/1000.; R low=-(R(-num)/1000.); int start=atoi(argv[2]),last=atoi(argv[3]);R z=atof(argv[4]);int maxL=atoi(argv[5]);int extra=atoi(argv[6]);
 vector<Interval> M;
 for(int j=argc>7?atoi(argv[7]):0;j<11;j++)for(int k=0;k<=(1<<j);k++){
  int u=N>>(j+1),lo=(2*k-1)*u,hi=(2*k+1)*u,d=min(k,1024-k);
  R prior=j==10&&d<512?ldexp(1.,-1-(d?32-__builtin_clz(d):0)):0;
  R cap=atof(argv[8]);
  R edge=j<10&&(k==0||k==(1<<j))?max(1.,cap/u):1.;
  M.push_back({max(0,lo),min(N,hi),lo,hi,j,min(prior,1./cap),max(1.,cap/u),j<10?(k==0?1:k==(1<<j)?2:0):prior?(k<512?4:8):0});
 }
 for(int L=1;L<=maxL;L++){
  int J=1;while(J<extra&&L*(1<<(J+1))<=1024)++J;
  // state [r,l] stores prefix sum over previous right ends through l
  vector<array<double,16>> left(N);
  for(int limit=L-1;limit<=L;limit++){
  vector<int> first(N+1,N+5),offset(N+1),end(N+1);
  vector<vector<int>> incoming(N+1);
  for(int i=0;i<(int)M.size();i++){
    auto [a,b,lo,hi,j,v,e,f]=M[i];
    if(b==N)continue;
    first[b]=min(first[b],max(0,a-limit)); incoming[b].push_back(i);
  }
  first[0]=0; offset[0]=0; end[0]=1;
  vector<Arc> arcs;
  vector<int> stop(N+1);
  for(int b=1;b<N;b++){
    first[b]=min(first[b],b);
    offset[b]=end[b-1]-first[b];end[b]=offset[b]+b;
    for(int i:incoming[b]){
      int a=M[i].a;
      if(a<=limit)arcs.push_back({0,offset[b],i});
      for(int r=max(1,a-limit);r<b;r++){
        int z=min(a-limit-1,r-1);
        if(z>=first[r])arcs.push_back({offset[r]+z,offset[b]+r,i});
      }
    }
    stop[b]=arcs.size();
  }
  constexpr int D=16; R prices[16]={0.001,0.002,0.003,0.004,0.005,0.006,0.007,0.008,0.009,0.01,0.011,0.012}; struct Vec{R a[D];}; vector<Vec> weight(M.size()),v(end[N-1]),P(N);
  P[0].a[0]=v[0].a[0]=1;
  for(int y=1;y<=N-L;y++){
   int A[11];for(int j=0;j<J;j++)A[j]=((y<<j)+1024)%W;
   for(int i=0;i<(int)M.size();i++){
    auto t=M[i];
    R best=0,remaining=last;
    for(int j=start;j<J&&remaining>0;j++){
      int len=(t.hi-t.lo)<<j;
      if(len>=2048){best+=remaining/2048;break;}
      int b=(t.lo*(1<<j)-A[j]+W*1024)%W;
      int slots=(L<<j)+1,full=len/W,rem=len%W;
      int s=(b<slots?min(slots-b,rem):0)+min(slots,max(0,b+rem-W));
      if(!s&&!full)continue;
      R n=min(remaining,(R)s);
      best+=n*(1+full)/len;remaining-=n;
      if(full){n=min(remaining,(R)(slots-s));best+=n*full/len;remaining-=n;}
    }
    weight[i].a[0]=p+best;weight[i].a[1]=t.flag<4?p*t.edge:t.prior*(1+best/low);
   }
   fill(v.begin()+1,v.begin()+end[y],Vec{});
   int n=0;
   for(int i=1;i<=y;i++){
    while(n<stop[i]){
     auto a=arcs[n++];
     auto &dst=v[a.vertex];auto &src=v[a.parent];auto &w=weight[a.marker];
     for(int d=0;d<D;d++)dst.a[d]+=src.a[d]*w.a[0];
     int f=M[a.marker].flag;
     if(f)for(int d=0;d<D;d++)if(!(d&f))dst.a[d|f]+=src.a[d]*w.a[1];
    }
    for(int j=end[i-1]+1;j<end[i];j++)for(int d=0;d<D;d++)v[j].a[d]+=v[j-1].a[d];
   }
   P[y]=end[y]>end[y-1]?v[end[y]-1]:Vec{};
  }
  if(limit<L){
   for(int y=0;y<=N-L;y++)copy(P[y].a,P[y].a+D,left[y].begin());
   continue;
  }
  R total[3]={};
  for(int y=0;y<=N-L;y++)for(int i=0;i<D;i++)for(int j=0;j<D;j++){
   int r=((j&5)<<1)|((j&10)>>1);
   if(i&r)continue;
   int m=i|r;
   if(m==0||m==9||m==6||m==15)total[__builtin_popcount(m)/2]+=left[y][i]*P[N-L-y].a[j];
  }
  printf("%d %.0f %d %a %a %a\n",last,double(num),L,total[0],total[1],total[2]);
 }
}
assert(!fetestexcept(FE_OVERFLOW|FE_INVALID|FE_DIVBYZERO));}
