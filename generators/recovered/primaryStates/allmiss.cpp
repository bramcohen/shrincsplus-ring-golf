#include <iostream>
#include <cstdlib>
#include <unordered_map>
using namespace std;
int main(){
 char line[256]; fgets(line,sizeof line,stdin);
 unordered_map<int,int> cells[11];int last=-1,diff[11]={},missing[11]={};long long count[11]={};
 while(fgets(line,sizeof line,stdin)){
 char*p=line;
 auto read=[&](){char *e;int a=strtol(p,&e,10);p=e+1;return a;};
 int u=read(),q=read(),b=read(),i=read(),k=read(),x=read(),y=read(),z=read(),t=read();
 int key=(((((((*p=='o')*29+q)*2+i)*32+k)*32+x)*32+y)*32+z)*27+t;
 int cut=atoi(strchr(p,',')+1);
 if(u==16)cells[b][key]=cut;
 else{auto it=cells[b].find(key);count[b]++;if(it==cells[b].end()){missing[b]++;if(b>=5&&q<=17&&q>=14&&*p=='o')cerr<<line;}else if(it->second!=cut)diff[b]++;}
 }
 for(int b=0;b<11;b++)cout<<b<<" w16 "<<cells[b].size()<<" others "<<count[b]<<" missing "<<missing[b]<<" diff "<<diff[b]<<endl;
}
