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
struct Interval {int a,b,lo,hi,j; R weight;};
struct Arc{int parent,vertex,marker;};
int main(int argc,char**argv){
 R p=atof(argv[1]); int start=atoi(argv[2]),last=atoi(argv[3]);R z=atof(argv[4]),price=atof(argv[9]),ex=atof(argv[10]);int maxL=atoi(argv[5]);int extra=atoi(argv[6]);
 vector<Interval> M;
 for(int j=argc>7?atoi(argv[7]):0;j<11;j++)for(int k=0;k<=(1<<j);k++){
  int u=N>>(j+1),lo=(2*k-1)*u,hi=(2*k+1)*u,d=min(k,1024-k);
  R prior=j==10&&d<512?ldexp(1.,-1-(d?32-__builtin_clz(d):0)):0;
  R cap=atof(argv[8]);
  R edge=j<10&&(k==0||k==(1<<j))?max(1.,cap/u):1.;
  M.push_back({max(0,lo),min(N,hi),lo,hi,j,(p+min(prior,1./cap))*edge});
 }
 for(int L:{atoi(argv[5])}){
  int G=atoi(argv[12]);int J=1;while(J<extra&&G*(1<<(J+1))<=1024)++J;
  R scale=1,bonus[11],endbonus[11];
  for(int j=0;j<J;j++){
   R a=expm1(z/(1<<j)),b=expm1(z/(2<<j));
   R premium=1+price*pow((1<<j)-1,ex);a*=premium;b*=premium;
   scale*=pow(1+p*a,(G<<j)-1)*pow(1+p*b,2);
   bonus[j]=a/(1+p*a); endbonus[j]=b/(1+p*b);
  }
  // state [r,l] stores prefix sum over previous right ends through l
  vector<R> left(N);
  {
  vector<int> first(N+1,N+5),offset(N+1),end(N+1);
  vector<vector<int>> incoming(N+1);
  for(int i=0;i<(int)M.size();i++){
    auto [a,b,lo,hi,j,v]=M[i];
    if(b==N)continue;
    first[b]=min(first[b],max(0,a-(L-1))); incoming[b].push_back(i);
  }
  first[0]=0; offset[0]=0; end[0]=1;
  vector<Arc> arcs;
  vector<int> stop(N+1);
  for(int b=1;b<N;b++){
    first[b]=min(first[b],b);
    offset[b]=end[b-1]-first[b];end[b]=offset[b]+b;
    for(int i:incoming[b]){
      int a=M[i].a;
      if(a<L)arcs.push_back({0,offset[b],i});
      for(int r=max(1,a-(L-1));r<b;r++){
        int z=min(a-(L-1)-1,r-1);
        if(z>=first[r])arcs.push_back({end[r]-1,offset[b]+r,i});
      }
    }
    stop[b]=arcs.size();
  }
  vector<R> weight(M.size()),v(end[N-1]),P(N);
  P[0]=1; v[0]=1;
  for(int ymin=1;ymin<=N-L;ymin+=atoi(argv[11])){
   int ymax=min(N-L,ymin+atoi(argv[11])-1);
   fill(weight.begin(),weight.end(),0.);
   for(int y=ymin;y<=ymax;y++){
   int A[11];for(int j=0;j<J;j++)A[j]=(((y+(L-G)/2)<<j)+1024)%W;
   for(int i=0;i<(int)M.size();i++){
    auto t=M[i];
    R best=0;
    for(int j=0;j<J;j++){
      int len=(t.hi-t.lo)<<j;
      int b=(t.lo*(1<<j)-A[j]+W*1024)%W;
      int slots=(G<<j)+1,full=len/W,rem=len%W;
      int s=(b<slots?min(slots-b,rem):0)+min(slots,max(0,b+rem-W))+full*slots;
      if(!s)continue;
      int ends=((W-b)%W<rem)+((slots-1+W-b)%W<rem)+2*full;
      if(len>=W){s=slots;ends=2;len=2048;} best+=((s-ends)*bonus[j]+ends*endbonus[j])/len;
    }
    weight[i]=max(weight[i],t.weight*(1+best));
   }
   }int y=ymax;fill(v.begin()+1,v.begin()+end[y],0);
   int n=0;
   for(int i=1;i<=y;i++){
    while(n<stop[i]){
     auto a=arcs[n++];
     v[a.vertex]+=v[a.parent]*weight[a.marker];
    }
    for(int j=end[i-1]+1;j<end[i];j++)v[j]+=v[j-1];
   }
   for(int t=ymin;t<=ymax;t++)P[t]=end[t]>end[t-1]?v[end[t]-1]:0;
  }
  left.swap(P);
  }
  vector<int> first(N+1,N+5),offset(N+1),end(N+1);
  vector<vector<int>> incoming(N+1);
  for(int i=0;i<(int)M.size();i++){
    auto [a,b,lo,hi,j,v]=M[i];
    if(b==N)continue;
    first[b]=min(first[b],max(0,a-L)); incoming[b].push_back(i);
  }
  first[0]=0; offset[0]=0; end[0]=1;
  vector<Arc> arcs;
  vector<int> stop(N+1);
  for(int b=1;b<N;b++){
    first[b]=min(first[b],b);
    offset[b]=end[b-1]-first[b];end[b]=offset[b]+b;
    for(int i:incoming[b]){
      int a=M[i].a;
      if(a<=L)arcs.push_back({0,offset[b],i});
      for(int r=max(1,a-L);r<b;r++){
        int z=min(a-L-1,r-1);
        if(z>=first[r])arcs.push_back({end[r]-1,offset[b]+r,i});
      }
    }
    stop[b]=arcs.size();
  }
  vector<R> weight(M.size()),v(end[N-1]),P(N);
  P[0]=1; v[0]=1;
  for(int ymin=1;ymin<=N-L;ymin+=atoi(argv[11])){
   int ymax=min(N-L,ymin+atoi(argv[11])-1);
   fill(weight.begin(),weight.end(),0.);
   for(int y=ymin;y<=ymax;y++){
   int A[11];for(int j=0;j<J;j++)A[j]=(((y+(L-G+1)/2)<<j)+1024)%W;
   for(int i=0;i<(int)M.size();i++){
    auto t=M[i];
    R best=0;
    for(int j=0;j<J;j++){
      int len=(t.hi-t.lo)<<j;
      int b=(t.lo*(1<<j)-A[j]+W*1024)%W;
      int slots=(G<<j)+1,full=len/W,rem=len%W;
      int s=(b<slots?min(slots-b,rem):0)+min(slots,max(0,b+rem-W))+full*slots;
      if(!s)continue;
      int ends=((W-b)%W<rem)+((slots-1+W-b)%W<rem)+2*full;
      if(len>=W){s=slots;ends=2;len=2048;} best+=((s-ends)*bonus[j]+ends*endbonus[j])/len;
    }
    weight[i]=max(weight[i],t.weight*(1+best));
   }
   }int y=ymax;fill(v.begin()+1,v.begin()+end[y],0);
   int n=0;
   for(int i=1;i<=y;i++){
    while(n<stop[i]){
     auto a=arcs[n++];
     v[a.vertex]+=v[a.parent]*weight[a.marker];
    }
    for(int j=end[i-1]+1;j<end[i];j++)v[j]+=v[j-1];
   }
   for(int t=ymin;t<=ymax;t++)P[t]=end[t]>end[t-1]?v[end[t]-1]:0;
  }
  R sum=0;vector<pair<double,int>> vv;
for(int y=0;y<=N-L;y++){R w=left[y]*P[N-L-y];sum+=w;vv.push_back({w,y});}
sort(vv.rbegin(),vv.rend());
if(getenv("SHOW")){R cum=0;for(int i=0;i<512;i++){cum+=vv[i].first;if(i<4||i==15||i==63||i==255||i==511)fprintf(stderr,"%d:%d %.2f%% ",i+1,vv[i].second,100*cum/sum);}fprintf(stderr,"\n");}
  printf("%d %.13g\n",L,sum*scale*exp(-z*G));fflush(stdout);
 }
}
