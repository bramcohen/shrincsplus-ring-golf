#include <cfenv>
#include <cstdio>
#include<cassert>
#pragma STDC FENV_ACCESS ON
// Count minimal gap covers by committed future bits, grouped by maximum generation.
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <iomanip>
#include <vector>
using namespace std;
constexpr int N=29;
struct Arc {int a,b,j;};
struct State {double tot[N][N],late[N][N];};
int main(){
  assert(!fesetround(FE_UPWARD));double weights[4][11];for(auto& a:weights)for(auto& z:a)assert(scanf("%la",&z)==1);
  int l,H,g;
  while(cin>>l>>H>>g){
    int n=l<<H;
    vector<Arc> arcs;
    vector<int> low(n+2),off(n+2);
    for(int b=1;b<=n;b++)low[b]=b;
    for(int j=0;j<H;j++){
      int u=1<<(H-1-j);
      for(int x=0;x<=(l<<j);x++){
        int a=max(0,(2*x-1)*u),b=min(n,(2*x+1)*u);
        arcs.push_back({a,b,j});
        low[b]=min(low[b],max(0,a-g));
      }
    }
    sort(arcs.begin(),arcs.end(),[](Arc x,Arc y){return x.a<y.a;});
    int size=0;
    for(int b=1;b<=n;b++){off[b]=size-low[b];size+=b-low[b];}
    vector<State> dp(size);
    vector<vector<Arc>> moves(n+1);
    for(auto arc:arcs)for(int r=max(0,arc.a-g);r<arc.b;r++){
       if(r && arc.a<=low[r]+g)continue;
       moves[r].push_back(arc);
    }
    for(int z=0;z<4;z++){
      double prices[11];for(int j=0;j<H;j++)prices[j]=weights[z][j];
      fill(dp.begin(),dp.end(),State{});
      double answer[N][N]={};
      for(int r=0;r<=n;r++){
        State sum{};
        int p=low[r];
        if(!r)sum.tot[0][0]=1;
        auto add=[&](int to){
           for(;p<min(r,to);p++){
             auto &u=dp[off[r]+p];
             for(int k=1;k<N;k++){
               for(int i=0;i<=k;i++)sum.tot[k][i]+=u.tot[k][i];
               for(int i=0;i<=k;i++)sum.late[k][i]+=u.late[k][i];
             }
           }
        };
        for(auto [a,b,j]:moves[r]){
          add(a-g);
          auto &v=dp[off[b]+r];
          double w=prices[j];
          auto &curr=(j==H-1)?sum.tot:sum.late;
          for(int k=1;k<N;k++){
             v.tot[k][0]+=sum.tot[k-1][0];
             v.late[k][0]+=curr[k-1][0];
             for(int i=1;i<=k;i++){
              v.tot[k][i]+=sum.tot[k-1][i]+sum.tot[k-1][i-1]*w;
              v.late[k][i]+=curr[k-1][i]+curr[k-1][i-1]*w;
             }
             
          }
        }
        if(r+g>=n){
          add(n-g);
          for(int k=1;k<N;k++)for(int i=0;i<=k;i++)answer[k][i]+=sum.late[k][i];
        }
      }
      assert(fwrite(answer,sizeof(answer),1,stdout)==1);
    }
  }
  assert(!fetestexcept(FE_INVALID|FE_DIVBYZERO|FE_OVERFLOW));
}
