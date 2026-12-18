#include <unordered_map>
#include <vector>
using Grid=unordered_map<uint32_t,R>;

R choose[T][T];
R pwr(R x,int n){R a=1;while(n){if(n&1)a*=x;x*=x;n>>=1;}return a;}
int main(int argc,char **argv){
 data(false);cout<<setprecision(15);
 for(int n=0;n<T;n++){
  choose[n][0]=1;
  for(int k=1;k<=n;k++)choose[n][k]=choose[n-1][k-1]+choose[n-1][k];
 }
 for(int id:{1629,1630,1631,1632,1634,1637,1644,1652,1660,1668,3229,3230,3231,3232,3233,3234,3235,3237,3240,3246,3272,6429,6430,6431,6432,6433,6434,6436,6438,6442,6452,6477}){
  int layer=id<3200?0:id<6400?1:2, q=id%100;
  const R eps=ldexp(1.L,-140+max(0,(q-30)/3)-2*layer);
  int u=16<<layer;if(argc>=2&&atoi(argv[1])!=u)continue;if(argc>=3&&atoi(argv[2])!=q)continue;
  Grid A,B;
  R skip=0;
  for(int k=0;k<=q;k++){
   R p=choose[q][k]*pwr(1.L/u,k)*pwr(1-1.L/u,q-k);
   if(k<=28) A[k<<22]=p;
  }
  for(int j=0;j<11;j++){
   auto &L=K[j==0?0:j==1?1+layer:j<8?4:5];
   R rate=0;
   for(int t=max(7-layer,4*j);t<4*j+4;t++){
    long long M=1LL<<t;
    rate=max(rate,((u*M+2048)/2049-M/2049)/(2.L*M*(u-1)));
   }
   if(j>=3)rate=max(rate,1.L/4096);
   B.clear();
   for(auto [h,v]:A){
    int k=h>>22,x=h>>16&63,y=h>>10&63,z=h>>4&63,tag=h>>1&7,e=h&1;
    int n=q-k-x-y-z, m=__builtin_popcount(tag>>1),ny=tag&2?0:y;
    int both=z+y-ny+n;
    R E=(y+z-ny+3*m)/2048.L+n*rate,D=E+ny/2048.L;
    R omitted=v;
    for(int r=0;r<=28-k-x;r++){
     if(r+k>=N||omitted<eps){skip+=min(v,omitted);break;}
     int rem=min(y,28-k-x-r),newtag=2*((tag&1)|(rem?(tag&2):0));
     int base=((k+r)<<16)+(x<<10)+(rem<<4)+(newtag<<1);
     // Maclaurin applied to the labels eligible on both halves.
     R top[N]={};top[0]=v;
     for(int t=1;t<=min(both,r);t++)top[t]=top[t-1]*E*(both-t+1)/(both*t);
     R early[N]={};
     for(int b=0;b<=min(ny,r);b++){
      R w=top[r-b]*choose[ny][b]*ldexp(1.L,-11*b);
      for(int a=0;a<=r-b;a++)early[a]+=w*choose[r-b][a];
     }
     for(int a=0;a<=min(r,both);a++){
      R w=early[a];if(!w)continue;
      int b=r-a,idx=ik[k][a][b];
      for(int out=0;out<2;out++)for(int hit=e;hit<2;hit++){
       if(hit&&a<2&&b<2)continue;
       R *ker=L[e][out][hit]+idx;
       for(int i=0;i<=k+r;i++){
        R inc=w*ker[i];if(inc>eps)B[base+(i*((1<<22)-(1<<16)))+out+2*hit]+=inc;
        else skip+=inc;
       }
      }
     }
     omitted*=16*(E+D)/(r+1);
    }
   }
   swap(A,B);
   if(argc>3)cerr<<j<<" states "<<A.size()<<" skip "<<skip<<endl;
  }
  R out=0,last=0,deep=0;
  for(auto [h,v]:A){
   int k=h>>22,x=h>>16&63,y=h>>10&63,z=h>>4&63,tag=h>>1&7,e=h&1;
   int l=q-k-x-y-z,marked=tag>>2,newer=(tag>>1)&1;
   auto base=(newer||marked)?tail[k][z+newer*y][l]:tight[k][z][l];
   if(newer){
    base.m=2*base.m-tail[k][z+y-1][l].m;
    base.s=2*base.s-tail[k][z+y-1][l].s;
   }
   R fee=(4*z*(z-1)+4*z*l+l*(l-1)+marked*(24*(z-1)+12*l))/4194304.L;
   if(e){
    last+=v*base.s*fee;
    R A=2*z+6*marked+l,B=4*z+l+8*newer*y;
    R AB=8*z+24*marked+l,ABB=4*(AB-l)+l;
    R BB=16*z+l+64*newer*y,BBB=64*z+l+512*newer*y;
    R trip=(3*(A*(B*B-BB)-2*(AB*B-ABB))+2*(B*B*B-3*B*BB+2*BBB))/8589934592.L;
    assert(trip>=0);
    deep+=v*base.s*trip;
   }else out+=v*base.m;
  }
  cout<<u<<' '<<q<<' '<<-log2l(out+last+skip)<<' '<<out<<' '<<last<<' '<<skip<<' '<<deep<<endl;
 }
}
