#include <set>
#include <cstdio>
#include <cstdlib>
#include <tuple>
#include <fstream>
#include <array>
using namespace std;
int main(){
 char line[256];if(!fgets(line,256,stdin))return 1;
 array<ofstream,66> out;
 for(int q=7;q<=28;q++)for(int j=0;j<3;j++){auto &f=out[3*(q-7)+j];f.open("qm"+to_string(q)+"u"+to_string(16<<j)+".csv");f<<line;}
 set<tuple<int,int,int,int,int>> pool;
 while(fgets(line,sizeof line,stdin)){
  char*p=line;
  auto take=[&](){char*e;int a=strtol(p,&e,10);p=e+1;return a;};
  int u=take(),q=take();if(q<7||q>28)continue;
  int b=take(),i=take(),k=take(),x=take(),y=take(),z=take(),t=take();
  int j=u==16?0:u==32?1:2;
  out[(q-7)*3+j]<<line;
  if(*p=='o'&&b>=5&&pool.emplace(q,b,i,k,x).second&&j!=0){
   out[3*(q-7)]<<"16,"<<q<<","<<b<<","<<i<<","<<k<<","<<x<<",0,0,0,other,0\n";
  }
 }
}
