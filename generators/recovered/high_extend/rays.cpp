// Necessary tests for the last four ordinary siblings and the guard.
// One helper receives every descendant visit and send along two extreme rays.
#include <algorithm>
#include <array>
#include <cassert>
#include <iomanip>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
constexpr int W=2049,R=2025;
using I=long long;using U=unsigned long long;using Z=__int128;
using A=array<int,8>;
struct Hit{int n[7],coef;};
struct Word{int a[4],w;};
int main(){
 vector<Word> words;Word v;
 while(cin>>v.a[0]>>v.a[1]>>v.a[2]>>v.a[3]>>v.w)words.push_back(v);
 vector<Hit> hits;Hit h;
 FILE *f=fopen("route_hits.txt","r");assert(f);
 while(fscanf(f,"%d",&h.coef)==1){for(int &x:h.n)if(fscanf(f,"%d",&x)!=1)return 2;hits.push_back(h);}
 fclose(f);assert(hits.size()==4981);
 // Bins of helper words avoiding each subset of direct send tests.
 map<A,I> terms;
 int n=0;
 for(auto a:words)n+=a.w;
 assert(n==R);
 vector<array<int,16>> miss;
 for(auto t:words){
  array<int,16> r{};
  for(auto a:words){
   int m=0;for(int j=0;j<4;j++)if(a.a[j]<t.a[j])m|=1<<j;
   for(int s=m;;s=(s-1)&m){r[s]+=a.w;if(!s)break;}
  }
  miss.push_back(r);
 }
 for(int dir=0;dir<16;dir++){
  map<array<int,3>,int> types;
  for(int p=0;p<16*W;p++){
   int y=p/16,full=0,send=0;
   for(int j=0;j<6;j++){
    int x=(2*y)%W,z=(x+1)%W;
    int bit=j<4?p>>(3-j)&1:0;
    // At guard layers grant all four grandchildren, independent of guard bits.
    for(int i=0;i<4&&i<=j;i++){
     int sib=(dir>>(3-i))^1;
     int m=3<<(2*i);
     if(i==j){
      if((bit?z:x)==sib)full|=m;
      if((bit?x:z)==sib)send|=m;
     }else for(int b=0;b<2;b++){
      int g=j-i;
      int ray=(sib<<g)+b*((1<<g)-1);
      bool touch=j==5?((ray-4*y+4*W)%W<4):x==ray||z==ray;
      if(touch)full|=1<<(2*i+b);
     }
    }
    if(j<4)y=bit?z:x;
   }
   int off=(4*(y-dir)+4*W)%W;
   int bucket=off<=3?off:off>=W-3?off+7-W:7;
   types[{full,send,bucket}]++;
  }
  for(int s=0;s<256;s++){
   int freq[16][8]={};
   for(auto [abc,num]:types){
    auto [a,b,j]=abc;if(a&s)continue;
    int m=0;for(int i=0;i<4;i++)if((b&s)&(3<<(2*i)))m|=1<<i;
    freq[m][j]+=num;
   }
   for(int i=0;i<(int)words.size();i++){
    A key{};
    for(int b=0;b<16;b++)if(miss[i][b])for(int j=0;j<8;j++)key[j]+=freq[b][j]*miss[i][b];
    key[7]-=types[{0,0,7}]*R;terms[key]+=(__builtin_parity(s)?-1:1)*words[i].w;
   }
  }
 }

 long double C[13]={};
 for(auto [a,v]:terms)if(v){
   double D[13]={};
   for(auto &h:hits){
    I x=1020LL*a[7];for(int j=0;j<7;j++)x+=I(1020-h.n[j])*a[j];
    assert(x>=0);
    double z=x/(16.*R*1020),p=h.coef;
    for(int i=1;i<=12;i++){p*=z;D[i]+=p;}
   }
   for(int i=1;i<=12;i++)C[i]+=D[i]*v;
 }
 cout<<setprecision(16);
 for(int i=1;i<=12;i++)cout<<i<<" "<<C[i]/(16.L*R*1020)<<endl;
}
