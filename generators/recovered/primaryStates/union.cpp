#include <set>
#include <cstdio>
#include <cstdlib>
#include <tuple>
#include <fstream>
#include <array>
using namespace std;
int main(){
 char line[256];if(!fgets(line,256,stdin))return 1;
 array<ofstream,12> out;
 for(int q=14;q<=17;q++)for(int j=0;j<3;j++){auto &f=out[3*(q-14)+j];f.open("qm"+to_string(q)+"u"+to_string(16<<j)+".csv");f<<line;}
 set<tuple<int,int,int,int,int>> pool;
 while(fgets(line,sizeof line,stdin)){
  char*p=line;
  auto take=[&](){char*e;int a=strtol(p,&e,10);p=e+1;return a;};
  int u=take(),q=take();if(q<14||q>17)continue;
  int b=take(),i=take(),k=take(),x=take(),y=take(),z=take(),t=take();
  int j=u==16?0:u==32?1:2;
  out[(q-14)*3+j]<<line;
  if(*p=='o'&&b>=5&&pool.emplace(q,b,i,k,x).second&&j!=0){
   out[3*(q-14)]<<"16,"<<q<<","<<b<<","<<i<<","<<k<<","<<x<<",0,0,0,other,0\n";
  }
 }
}
