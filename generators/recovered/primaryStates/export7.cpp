// Replay batched backward steps. Input files are the exported state menus,
// the six all-degree rate banks and the rounded terminal menus.
#include <gmpxx.h>
#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <array>
#include <unordered_map>
#include <algorithm>
#include <cassert>
using namespace std;
using Z=mpz_class;
using Map=unordered_map<int,Z>;
struct Term{int o,t,s; Z v;};
vector<Term> rates[6][29][29][29][2];
int rad[6],n,u;
struct Row{int i,k,x,y,z,t,other,cut;};
int key(int i,int k,int x,int y,int z,int t,int other){
 return (((((other*2+i)*32+k)*32+x)*32+y)*32+z)*32+t;
}
int key(Row w){return key(w.i,w.k,w.x,w.y,w.z,w.t,w.other);}
int broad(int i,int k,int x){return key(i,k,x,0,0,0,1);}
void accum(Z& r,const Z& a,const Z& b){mpz_addmul(r.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t());}
Z power(int a,int b){Z r;mpz_ui_pow_ui(r.get_mpz_t(),a,b);return r;}
vector<Row> menu[11];
Map pages[12];
void readEnds(){
 for(auto& a:pages)a.clear();
 ifstream f("Uniform2754ChainOrderedProofNativeQ"+to_string(n)+(n>=20?"Tail3.csv":"Rounded.csv"));
 assert(f);string s;getline(f,s);
 while(getline(f,s)){
  replace(s.begin(),s.end(),',',' ');istringstream h(s);
  int q,b,c;Row w{};string kind;Z z;
  h>>q>>b>>w.i>>w.k>>w.x>>w.y>>w.z>>w.t>>kind>>c>>z;
  assert(h&&q==n&&b>=8&&b<=10&&c>=0&&c<4);
  w.other=kind=="other";assert(pages[4*b-32+c].emplace(key(w),z).second);
 }
}
Map step(int b,const Map& after,int pad){
 int m=b==0?0:b==1?(u==16?1:u==32?2:3):b<8?4:5;
 int d=b<3?4096*(u-1):b==3?8192*(u-1):b==4?131072*(u-1):4096;
 int num=b==0?0:b<3?u:b==3?2*u-1:b==4?32*u-31:1;
 int R=16*rad[m];Z scale=power(d,n)*4*power(R,n+1);
 Z factors[29][29];
 for(int k=0;k<=n;k++)for(int j=0;j+k<=n;j++)
  factors[k][j]=power(d,n-j)*power(R,n-j-k);
 Map result,cache;
 for(auto w:menu[b]){
  auto [i,k,x,y,z,tag,other,cut]=w;int r=x+y+z;
  assert(r+k<=n);
  Z payment=0;
  for(int pool=0;pool<2;pool++){
   if(pool?cut>n-k:!cut)continue;
   int code=key(i,k,r,cut,0,0,0);
   if(pool&&cache.count(code)){payment+=cache.at(code);continue;}
   int top=pool?n-k:min(n-k,cut-1);
   vector<Z> W((top+1)*(top+1));W[0]=1;int used=0;
   auto at=[&](int e,int l)->Z&{return W[e*(top+1)+l];};
   auto feed=[&](int a,int c){
    for(int j=min(used++,top-1);j>=0;j--)for(int e=0;e<=j;e++){
     int l=j-e;auto& v=at(e,l);if(v==0)continue;
     if(a)at(e+1,l)+=v*a;
     if(c)at(e,l+1)+=v*c;
    }
   };
   int ty=tag/3%3,tz=tag/9,h=d/2048;
   if(pool){for(int j=0;j<r;j++){int v=j<2?4*h:h;feed(v,v);}}
   else{
    for(int j=0;j<y;j++)if(ty&&!j)feed(4*h,4*h);else feed(0,h);
    for(int j=0;j<z;j++)feed(tz&&!j?4*h:h,h);
   }
   for(int j=0;j<n-k-r;j++)feed(num,num);
   Z sum=0;
   for(int a=pool?cut:0;a<=top;a++)for(int e=0;e<=a;e++){
    int l=a-e,j=k+a;if(!at(e,l))continue;
    int rem=min(y,n-x-j);Z total=0;
    for(auto& term:rates[m][k][e][l][i]){
     int s=term.s;
     int to=pool?broad(term.o,s,min(n-s,r+j-s)):
       key(term.o,s,j-s,x,rem,2*(term.t!=0)+3*(tag%3)+9*(rem?ty:0),0);
     accum(total,term.v,after.at(to));
    }
    sum+=total*at(e,l)*factors[k][a];
   }
   if(pool)cache.emplace(code,sum);
   payment+=sum;
  }
  Z answer;mpz_cdiv_q(answer.get_mpz_t(),payment.get_mpz_t(),scale.get_mpz_t());
  result.emplace(key(w),answer+pad);
 }
 return result;
}
void price(){
 readEnds();Map combined;
 for(int p=32;p<44;p++){
  Map col;
  for(auto w:menu[p/4]){
   auto& E=pages[p-32];int t=key(w);
   if(E.count(t))col[t]=E.at(t);
   else{
    int r=w.x+w.y+w.z;
    while(r<=n-w.k&&!E.count(broad(w.i,w.k,r)))r++;
    col[t]=E.at(broad(w.i,w.k,r));
   }
  }
  auto save=[&](int b){for(auto w:menu[b])cout<<u<<" "<<n<<" "<<b<<" "<<p<<" "<<w.other<<" "<<w.i<<" "<<w.k<<" "<<w.x<<" "<<w.y<<" "<<w.z<<" "<<w.t<<" "<<col.at(key(w))<<endl;};
  for(int b=p/4-1;b>=8;b--){col=step(b,col,0);save(b);}
  for(auto& a:col)combined[a.first]+=a.second;
 }
 combined=step(7,combined,12);for(auto w:menu[7])cout<<u<<" "<<n<<" 7 0 "<<w.other<<" "<<w.i<<" "<<w.k<<" "<<w.x<<" "<<w.y<<" "<<w.z<<" "<<w.t<<" "<<combined.at(key(w))<<endl;exit(0);
 Z scalar=0;
 for(int k=0;k<=n;k++){
  Z bin;mpz_bin_uiui(bin.get_mpz_t(),n,k);
  scalar+=bin*power(u-1,n-k)*combined.at(key(0,k,0,0,0,0,0));
 }
 Z denom=power(u,n)*power(4096,n)*4*power(16*rad[5],n+1)*power(2,72)*power(2048,n);
 cout<<n<<" "<<u<<" "<<scalar<<" "<<denom<<endl;
 for(auto& a:menu)a.clear();
}
int main(int argc,char** argv){
 assert(argc>2);
 for(int m=0;m<6;m++){
  ifstream in(string(argv[1])+"/rates28b"+to_string(m));assert(in);
  int b,k,e,l,i,o,t;
  while(in>>b>>rad[m]>>k>>e>>l>>i>>o>>t){
   assert(m==b&&k+e+l<=28);
   for(int s=0;s<=k+e+l;s++){
    Z v;in>>v;assert(in);
    if(v!=0)rates[m][k][e][l][i].push_back({o,t,s,v});
   }
  }
 }
 for(int f=2;f<argc;f++){
  ifstream in(argv[f]);assert(in);
  string s;getline(in,s);
  while(getline(in,s)){
   replace(s.begin(),s.end(),',',' ');istringstream h(s);
   int q,v,b;Row w;string kind;
   h>>v>>q>>b>>w.i>>w.k>>w.x>>w.y>>w.z>>w.t>>kind>>w.cut;assert(h);
   if(n&&(n!=q||u!=v))price();
   n=q;u=v;w.other=kind=="other";menu[b].push_back(w);
  }
  if(n)price();n=0;
 }
}

