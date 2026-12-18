
#include <iostream>
#include <array>
#include <vector>
#include <unordered_map>
using namespace std;
int main(){
 array<int,8>x;vector<array<int,8>> h;
 FILE *f=fopen("route_hits.txt","r");
 while(fscanf(f,"%d",&x[0])==1){for(int j=1;j<=7;j++)if(fscanf(f,"%d",&x[j])!=1)return 2;h.push_back(x);}
 while(cin>>x[1]){
  for(int j=2;j<=7;j++)cin>>x[j];
  unordered_map<long long,int> weights;
  for(auto &r:h){
   long long z=0;
   for(int j=1;j<=7;j++)z+=1LL*(1020-r[j])*x[j];
   weights[z]+=r[0];
  }
  for(auto [y,v]:weights)if(v)cout<<y<<" "<<v<<" ";
  cout<<"\n";
 }
}
