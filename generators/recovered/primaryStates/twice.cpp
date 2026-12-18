#include <algorithm>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <vector>
using namespace std;
using F=long double;
struct Edge {int l,j;F cost,ret;};
struct Sum{int x;F val;};
vector<Edge> incoming[2048];
vector<F> side(int g,int gap,F price,F ret,bool shortcut){
 vector<F> S(2048);
 vector<vector<Sum>> prefix(2048);
 S[0]=1;
 for(int b=1;b<2048;b++){
   vector<F> raw(b);
   for(auto a:incoming[b]){
     F value=(price*a.cost+a.ret*ret)*(1+4*min(1.L,(3*g+2.L)/(2048>>a.j)));
     for(int r=max(0,a.l-gap);r<b;r++){
       F v=S[r];
       if(r&&!shortcut){
         auto &P=prefix[r];
         auto it=lower_bound(P.begin(),P.end(),a.l-gap,[](Sum x,int y){return x.x<y;});
         if(it==P.begin())continue;
         v=prev(it)->val;
       }
       raw[r]+=value*v;
     }
   }
   for(int r=0;r<b;r++)if(raw[r])prefix[b].push_back({r,S[b]+=raw[r]});
 }
 return S;
}
int main(){
 for(int j=0;j<11;j++)for(int k=0;k<=1<<j;k++){
   int u=1024>>j,b=(2*k+1)*u,f=min(k,1024-k);
   if(b>=2048)continue;
   F prior=j==10&&f<512?1.L/(2LL<<(f?32-__builtin_clz(f):0)):0;
   F edge=j<10&&(k==0||k==(1<<j))?max(1.L,48.L/u):1.L;
   incoming[b].push_back({max(0,(2*k-1)*u),j,edge,min(prior,1.L/24)});
 }
 F A[29][29]={};
 for(int i=1;i<=28;i++){int g;cin>>g;for(auto& v:A[g])cin>>v;}
 for(bool shortcut:{false,true})for(F r:{1.L,.75L,.5L,.25L,.125L}){
   F total=0;
   F p=1.L/134;
   for(int g=1;g<=28;g++){
     F C=0;
     for(int i=0;i<=28;i++)C=max(C,A[g][i]/powl(p,i));
     if(!C)continue;
     auto L=side(g,g-1,p,r,shortcut),R=side(g,g,p,r,shortcut);
     F sum=0;
     for(int y=0;y<=2048-g;y++)sum+=L[y]*R[2048-g-y];
     total+=C*sum/(r*r);
   }
   cout<<shortcut<<" "<<r<<" "<<setprecision(15)<<total<<endl;
 }
}
