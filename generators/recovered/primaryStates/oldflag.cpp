#include <sstream>
#include <unordered_map>
// Independent exact integer pricing under the threshold-4 policy, for loads 9-28.
// GMP holds all packed polynomials, invoice weights and final numerators.
#include <array>
#include <algorithm>
#include <cassert>
#include <vector>
#include <map>
#include <fstream>
#include <iostream>
#include <ctime>
#include <gmpxx.h>
using namespace std;
using Z=mpz_class;
constexpr int N=29,W=768;
struct Input {int n,b,i,k,x,y,z,t; string kind;};
using Shape=array<int,8>;
using Tick=array<unsigned long,4>;
using Rates=array<Tick,8>;
static Z rate[4][N][N][N][2][2];
static Z pool[45][N][N][N],goal[45][N][N][N];
static map<Shape,Z> invoices[45];
static map<Rates,vector<int>> bands[45];
static vector<Input> inputs;
static int hi;
static Z linear(const Z& v,long x,long y) {return v*x+((v*y)<<W);}
static void populate(string root,string deck) {
    ifstream in(root+"/partial");
    for(int c=0;c<3;c++) for(int mask=0;mask<(2<<c);mask++) {
        int num,r;in>>num>>r;assert(in&&r==2025);
        int u=2*__builtin_popcount(mask&3),v=2*__builtin_popcount(mask>>2);
        while(num--){
            long h,x,y,z,q,m,g;in>>h>>x>>y>>z>>q>>m>>g;assert(in);
            Z a=h*(mask?16:64);
            for(int j=0;j<__builtin_popcount(mask);j++){
                long i,b;in>>i>>b;a=linear(a,i,b)*(64*2025);
            }
            for(int e=u;e<=hi;e++){
                Z b=a;
                for(int j=0;j<u;j++)b*=e-j;
                for(int l=v;l<=hi-e;l++){
                    if(c<2&&l)break;
                    Z f=b;
                    for(int j=0;j<v;j++)f*=l-j;
                    for(int k=0;k<=hi-e-l;k++){
                        rate[c][k][e][l][mask%2][bool(mask)]+=f;
                        f=linear(f,x,y);
                    }
                    b=linear(b,m,g);
                }
                a=linear(a,z,q);
            }
        }
    }
    ifstream f(deck);int j,r,k,e,l,i,o,t;
    while(f>>j>>r>>k>>e>>l>>i>>o>>t){
        assert(j==5&&r==2025);
        for(int s=0;s<=k+e+l;s++){
            Z a;f>>a;assert(f&&a>=0);
            if(k+e+l<=hi&&o)rate[3][k][e][l][i][t==2]+=(a*(t==1?2:1))<<(W*s);
        }
    }
    for(int c=0;c<4;c++)for(k=0;k<=hi;k++)for(e=0;e<=hi-k;e++)for(l=0;l<=hi-k-e;l++)
      for(i=0;i<2;i++)for(o=0;o<2;o++){
        Z v=rate[c][k][e][l][i][o];
        assert(v>=0);
        for(int a=0;a<=k+e+l;a++){
            Z part;mpz_fdiv_r_2exp(part.get_mpz_t(),v.get_mpz_t(),W);
            assert(mpz_sizeinbase(part.get_mpz_t(),2)<=620);
            v>>=W;
        }
        assert(!v);
    }
}

static Z amounts[29][4][5];
static Z costAt(Input w,int c){
    int n=w.n,k=w.k,x=w.x,y=w.y,z=w.z,t=w.t;
    bool fine=w.kind=="kept";
    Z h[N][N];h[0][0]=1;
    int len=0;
    auto add=[&](int b,int l){
        len++;
        for(int j=len;j>=0;j--)for(int a=len-j;a>=0;a--){
            if(j)h[j][a]+=h[j-1][a]*b;
            if(a)h[j][a]+=h[j][a-1]*l;
        }
    };
    for(int j=0;j<n-k-x-y-z;j++)add(1,1);
    if(fine){
        for(int j=0;j<y;j++){
            int m=j?1:1<<(t/3%3);
            add(m==4?8:0,2*m);
        }
        for(int j=0;j<z;j++)add(j?2:2*(1<<(t/9)),2);
    }else for(int j=0;j<x+y+z;j++)add(j<2?8:2,j<2?8:2);
    {
        int p=4*w.b+c+1;Z total=0;
        for(int d=0;d<=len;d++){
            int a=k+d;Z block=0;
            for(int o=0;o<=1;o++){
                Z r=0;
                for(int e=c<2?d:0;e<=d;e++){
                    if(!h[e][d-e])continue;
                    mpz_addmul(r.get_mpz_t(),rate[c][k][e][d-e][w.i][o].get_mpz_t(),h[e][d-e].get_mpz_t());
                }
                for(int s=0;s<=a&&r!=0;s++){
                    Z v;mpz_fdiv_r_2exp(v.get_mpz_t(),r.get_mpz_t(),W);
                    r>>=W;
                    if(!v)continue;
                    assert(mpz_sizeinbase(v.get_mpz_t(),2)<750);
                    int rec=min(n,a+x+y+z);
                    int high=min(rec,int(a>0)+(fine?int(t%3>0)+int(t/3%3>0):2));
                    int med=min(rec,high+int(c==0&&(!fine||t/9)));
                    auto &price=amounts[rec][high][med];
                    mpz_addmul(block.get_mpz_t(),v.get_mpz_t(),price.get_mpz_t());
                }
                assert(!r);
            }
            Z power;mpz_ui_pow_ui(power.get_mpz_t(),32400,n-a);
            total+=(block*power)<<(12*(n-d));
        }
        return total;
    }
}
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
bool joint=false;
int target;
Z V[29][65][3][29];
void prepare(int q,int p){
 for(int rec=0;rec<=q;rec++)for(int h=0;h<=min(3,rec);h++)for(int m=h;m<=min(h+1,rec);m++){
   Z row[29];row[0]=1;
   for(int i=0;i<q;i++)for(int d=i+1;d>0;--d)row[d]+=row[d-1]*(d*(i<h?8:i<m?4:i<rec?2:1));
   Z best=0;
   for(int d=0;d<=q;d++){
    Z v=(row[d]*2*V[n][u][p][d]+power(2048,d)-1)/power(2048,d);
    if(v>best)best=v;
   }
   amounts[rec][h][m]=best;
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
#ifdef SHARE_FIVE
static Map shared5[29];
static unordered_map<int,Row> extra5[29][11];
// Include every pooled lookup requested by a second width before pricing
// the common rows. Fine lookups are still checked separately for coverage.
void shareKeys(const char *path){
 ifstream in(path);assert(in);
 string s;getline(in,s);
 while(getline(in,s)){
  if(s.find(",other,")==string::npos)continue;
  replace(s.begin(),s.end(),',',' ');istringstream h(s);
  int q,v,b;Row w;string kind;
  h>>v>>q>>b>>w.i>>w.k>>w.x>>w.y>>w.z>>w.t>>kind>>w.cut;
  assert(h&&kind=="other"&&q>=7&&q<=28&&b>=0&&b<11&&w.cut==0);
  w.other=1;
  if(v!=16&&b>=5&&14<=q&&q<=17)extra5[q][b].emplace(key(w),w);
 }
}
#endif
void price(){

 for(int date=32;date<=33;date++){
  prepare(n,date-31);Map combined;
  for(auto w:menu[8])combined[key(w)]=costAt({n,8,w.i,w.k,w.x,w.y,w.z,w.t,w.other?"other":"kept"},date-32);
  for(int b=7;b>=0;b--)combined=step(b,combined,0);
  Z scalar=0;
  for(int k=0;k<=n;k++){
    Z bin;mpz_bin_uiui(bin.get_mpz_t(),n,k);
    scalar+=bin*power(u-1,n-k)*combined.at(key(0,k,0,0,0,0,0));
  }
  Z denom=power(u,n)*power(4096,n)*4*power(16*rad[5],n+1)*65536;
  cout<<n<<" "<<u<<" "<<date<<" "<<scalar<<" "<<denom<<endl;
 }
 for(auto& a:menu)a.clear();
}
int main(int argc,char** argv){
 if(argc>1 && string(argv[1])=="--joint"){joint=true;argc--;argv++;}
 assert(argc>2);
 ifstream vs(string(argv[1])+"/factors.in");
 int nq,nu,nd;
 while(vs>>nq>>nu>>nd)for(int d=0;d<=nq;d++)vs>>V[nq][nu][nd][d];
 assert(V[28][64][2][28]>0);hi=atoi(argv[2]);populate(argv[1],string(argv[1])+"/rates28b5");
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
#ifdef SHARE_FIVE
 for(int f=3;f<argc;f++)shareKeys(argv[f]);
#endif
 for(int f=3;f<argc;f++){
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

