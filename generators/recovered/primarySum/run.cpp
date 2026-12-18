// Conditional response of the marker recurrence to per-label premiums.
// This computes geometry only, not a bound on the resulting physical bill.
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
using namespace std;
struct Edge {int c,x,k;};
int main(int argc,char**argv){
 if(argc!=8&&argc!=9)return 1;

 int q=atoi(argv[1]),j=atoi(argv[2]),s=atoi(argv[3]),w=atoi(argv[4]),sweep=atoi(argv[6]),method=atoi(argv[7]);
 double beta=atof(argv[5]);
 bool precise=getenv("LAG_PRECISE")!=nullptr;
 bool direct=getenv("LAG_WAIVE")!=nullptr;
 bool right=getenv("LAG_RIGHT")!=nullptr;
 double byDepth[32][10][31]={};
 int spans=1,stop[32]={q},at[32]={};
 if(getenv("LAG_PREFER")){
   if(scanf("%d",&spans)!=1||spans<1||spans>32)return 4;
   for(int i=0;i<spans;i++)if(scanf("%d",&stop[i])!=1)return 4;
   for(int d=0;d<q;d++)while(stop[at[d]]<d+1)if(++at[d]>=spans)return 4;
 }
 for(int i=0;i<spans;i++)for(int m=0;m<=(direct?9:0);m++)for(int r=0;r<(right?31:11);r++){
   double &v=byDepth[i][m][r];
   v=1;if(argc==9&&scanf("%lf",&v)!=1)return 2;
 }
 double endCost=getenv("LAG_END")?atof(getenv("LAG_END")):0;
 int end=987/s+1, W=end+1;
 vector<vector<Edge>> adj(W*W);
 vector<vector<int>> live(q+1);live[0]={0};
 for(int d=0;d<q;d++){
   vector<bool> seen(W*W);
   for(auto state:live[d]){
     int b=state/W,p=state%W,P=p?(p-1)*s+w:-1024;
     auto &a=adj[state];
     if(a.empty())for(int c=0;c<10;c++) {
       int t=1<<(9-c),lo=max((b*s+t)/(2*t),p?(P+t-1)/(2*t)+1:0),hi=min(1<<c,(b*s+w+t-1)/(2*t));
       for(int x=lo;x<=hi;x++)a.push_back({c,x,min(end,((2*x+1)*t+s-1)/s)});
     }
     for(auto e:a)if(e.k<end){
       int y=e.k*W+b+1;if(!seen[y]){seen[y]=true;live[d+1].push_back(y);}
     }
   }
 }
 vector<double>A(W*W),B(W*W),X(W*W),Z(W*W),Q(W*W),R(W*W);
 double base=0,sum=0,worst=0,with=0,top=0;
 for(int y=-sweep;y<1024;y+=sweep){
   double prem[10][513]={};
   if(y>=0)for(int c=0;c<10;c++)for(int x=0;x<=1<<c;x++){
     auto &P=prem[c][x];
     double slots[12]={};
     if(!x&&c<9){

       int z=1<<(8-c),L=512+(y>>1)+1023,H=512+((y+sweep-1)>>1)+1027;
       if(precise){++L;--H;}
       if(L<2049+z&&H>2049-z)slots[(j+10)/4]=(4<<c)-1;
     }
     int known=right&&x==(1<<c)&&(y>>(10-c))==0;
     for(int i=10;i<=min(10+c+known,(precise?42:44)-j);i++){
       int z=1<<(i-10),a=((2*x-1)*(1<<(9-c)))*z,b=((2*x+1-known)*(1<<(9-c)))*z;
       int L=(1024+y)*z+1023,H=L+sweep*z+3;
       if(precise){
         if(i>10){++L;--H;}
         else if(y%2)--H;
         else ++L;
       }
       int left=(L-a+2049)%2049;
       if(left>=b-a&&left+H-L<=2049)continue;
       double h=(1<<(11+c+known-i))-1;
       int ix=(j+i+1)/4;
       if(true)slots[ix]+=h;else slots[ix]=max(slots[ix],h);
     }
     for(double a:slots)P+=a;
     if(getenv("LAG_GROSS"))P*=4./3;
     if(endCost>0&&beta>0&&43-j-c<11+known){
       int z=1<<(33-j),a=((2*x-1)*(1<<(9-c)))*z,b=((2*x+1-known)*(1<<(9-c)))*z;
       for(int offset:{511,1023,1535}){
         int L=(1024+y)*z+offset,H=L+sweep*z+3;
         int left=(L-a+2049)%2049;
         if(left<b-a||left+H-L>2049){
           P+=endCost/beta*((1<<(j+c-32+known))-1);break;
         }
       }
     }
   }
   int f=0;while(f<9&&y>=0&&(y&(512>>f)))++f;
   double extra=y<0||f>=9?0:(8<<f)*1./q;
   for(int d=q-1;d>=0;d--){
     auto price=byDepth[at[d]][0];
     auto waived=byDepth[at[d]]+1;
     for(auto state:live[d]){
       int b=state/W,c=-1,len=0,gap=1;double relief=0,total=0,ex=0,rate=0,m[48]={},n[48]={};
       for(auto e:adj[state]){
         if(c!=e.c){
           total+=rate*m[len];ex+=rate*n[len];len=0;c=e.c;
           int t=1<<(endCost>0?11:min(11,43-j-c));gap=2048/t;rate=(q-d-2.)/(t-1)+1./(t/2-1)+1./(t/4-1);
         }
         int branch=(e.x==(1<<c)?c+1:0);
         double factor=1+beta*prem[c][e.x]/q;
         const bool active=right&&branch&&y>=0&&(y>>(10-c))==0;
         const int delta=active?((y>>(9-c))&1):0;
         auto terminal=[&](const double *prices){
           if(d<3)return 0.;
           if(!right)return prices[branch];
           if(!active)return prices[0];
           // A free marker bit. Only the left half of the site
           // interval remains in the idle or silent case.
           return (prices[branch+10*delta]+(1+beta*prem[c][e.x]/q)*prices[delta?20+branch:0])*.5;
         };
         if(active)factor=1.;
         double tail=e.k>=end?terminal(price):A[e.k*W+b+1];
         double second=e.k>=end?tail:X[e.k*W+b+1];
         if(direct&&f<9){
           double wa=e.k>=end?terminal(waived[f]):Q[e.k*W+b+1];
           relief+=rate*wa*factor;
           if(c==9&&e.x<(256>>f))second+=wa*(1.+(f<8&&e.x<(128>>f)?2.:0.))/(512>>f);
         }else if(c==9&&f<9&&e.x<(256>>f))second+=extra*tail;
         double val=tail*factor;
         m[len+1]=max(m[len],m[max(0,len+1-gap)]+val);
         n[len+1]=max(n[len],n[max(0,len+1-gap)]+second*factor);
         len++;
       }
       R[state]=relief;B[state]=total+rate*m[len];Z[state]=ex+rate*n[len];
     }
     A.swap(B);X.swap(Z);Q.swap(R);
   }
   if(y<0)base=A[0];
   else {sum+=A[0]*sweep/1024.;worst=max(worst,A[0]);with+=X[0]*sweep/1024.;top=max(top,X[0]);}
 }
 printf("%d %d %d %d %.5f %d %d %.12g %.12g %.12g %.12g %.12g\n",q,j,s,w,beta,sweep,method,base,sum,worst,with,top);
}
