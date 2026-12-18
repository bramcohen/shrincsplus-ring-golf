#define HIGH
#include "split.cpp"
#include <unordered_map>
int main(){
 tables();
 cout<<setprecision(12);
 for(int id:{1629,1630,1631,1632,1634,1637,1644,1652,1660,1668,3229,3230,3231,3232,3233,3234,3235,3237,3240,3246,3272,6429,6430,6431,6432,6433,6434,6436,6438,6442,6452,6477}){int q=id%100,layer=id<3200?0:id<6400?1:2;
  int u=16<<layer;
  unordered_map<int,R>A,B;
  R p=powl(1-1.L/u,q),skip=0;
  for(int k=0;k<=q;k++,p*=1.L/(u-1)*(q-k+1)/k){
   if(k<N) A[k<<21]=p;
  }
  for(int j=0;j<11;j++){
   auto &K=kernel[j==0?0:j==1?1+layer:j<8?4:5];
   R rate=0;
   for(int t=max(7-layer,4*j);t<4*j+4;t++){
    long long L=1LL<<t;
    rate=max(rate,((u*L+2048)/2049-L/2049)/(2.L*L*(u-1)));
   }
   if(j>=3)rate=max(rate,1.L/4096);
   B.clear();
   for(auto [h,v]:A){
    int k=h>>21,x=h>>14&127,y=h>>7&127,z=h&127,l=q-k-x-y;
    R e=(y+z)/512.L+(l-z)*rate,d=y/512.L+z/2048.L+(l-z)*rate;
    // Coefficientwise upper bound by exp(e X + d Y).
    R w=v;
    for(int a=0;a<=l+y;a++,w*=e/a){
     if(w*pow(8.L,a)<1e-49L){skip+=4*w*pow(8.L,a);break;}
     R r=w;
     for(int b=0;b<=l+y-a;b++,r*=d/b){
      int tot=k+a+b;
      R full=ldexp(r,3*(a+b));
      if(tot+x>=N)break;if(full<1e-49L){skip+=2*full;break;}
      int base=(tot<<14)+(x<<7)+min(y,N-1-tot-x);
      for(int i=0;i<=tot;i++){
       R inc=r*K[k][a][b][i].m;
       if(inc>1e-49L)B[base+i*((1<<21)-(1<<14))]+=inc;
       else if(inc>0)skip+=inc;
      }
     }
    }
   }
   swap(A,B);
  }
  R out=0;
  for(auto [h,v]:A){
   int k=h>>21,x=h>>14&127,y=h>>7&127,z=h&127;
   out+=v*tail[k][z][q-k-x-y-z].m;
  }
  cout<<u<<' '<<q<<' '<<-log2l(out+skip)<<' '<<out<<' '<<skip<<endl;
 }
}
