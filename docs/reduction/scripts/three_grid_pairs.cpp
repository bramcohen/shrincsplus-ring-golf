// One pair of linear forms per rank-law atom. Accumulate all 16
// incoming and outgoing pending-mask pairs before testing positivity.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <string_view>
using namespace std;
using Z=mpz_class;
using Vec=array<Z,4>;
using Poly=vector<Z>;
int offset(int s){return s*(s+1)*(s+2)/6;}
int pos(int s,int h,int k){return offset(s)+(s-h)*(s-h+1)/2+k;}
void add(Z& x,const Z& y,const Z& v){
    if(y!=0 && v!=0)mpz_addmul(x.get_mpz_t(),y.get_mpz_t(),v.get_mpz_t());
}
void mul(Poly& v,int n,const Vec& x,int mask){
 for(int s=n;s>=0;--s)
 for(int h=min(mask,s);h>=0;h--)
 for(int k=s-h;k>=0;--k){
   auto& z=v[pos(s,h,k)];
   z*=x[0];
   if(s>k+h)add(z,v[pos(s-1,h,k)],x[1]);
   if(k)add(z,v[pos(s-1,h,k-1)],x[2]);
   if(h)add(z,v[pos(s-1,h-1,k)],x[3]);
 }
}
// The slots calculator sends four forms (live, free, X, Y). Only the
// cases with one or two scheduled arrivals require separate products.
int slots(){
 int n,r,d;
 while(cin>>n>>r>>d){
    const int m=offset(n+1);
    int mask=d==20?n:0;
    vector<vector<Poly>> acc(16,vector<Poly>(9*(n+1)*(n+1)));
    auto key=[&](int l,int a,int b,int c){return ((l*(n+1)+a)*3+b)*3+c;};
    while(r--){
        Vec x,y,p,q;array<Z,16> coeff;
        for(auto row:{&x,&y,&p,&q})for(auto& a:*row)cin>>a;
        int sz=0,id[16];
        for(int i=0;i<16;i++){
            cin>>coeff[i];if(coeff[i]!=0)id[sz++]=i;
        }
        if(!cin)return 2;
        for(int b=0;b<=2;b++)for(int c=0;c+b<=2;c++){
            int t=b+c;
            if(!t||(b&&d==8))continue;
            Poly u(m);u[0]=1;
            for(int z=1;z<=t;z++)mul(u,z,z<=b?p:q,mask);
            for(int l=0;l<=n-t;l++){
                if(l)mul(u,l+t,x,mask);
                Poly v=u;
                for(int a=0;a<=n-l-t;a++){
                    int N=l+a+t;
                    if(a)mul(v,N,y,mask);
                    auto posn=key(l,a,b,c);
                    for(int ii=0;ii<sz;ii++){
                        int i=id[ii];
                        auto &dst=acc[i][posn];
                        if(dst.empty())dst.resize(offset(N+1));
                        for(int s=0;s<=N;++s){
                            int lo=pos(s,min(s,mask),0),hi=offset(s+1);
                            for(int j=lo;j<hi;j++)if(v[j]!=0)
                                mpz_addmul(dst[j].get_mpz_t(),v[j].get_mpz_t(),coeff[i].get_mpz_t());
                        }
                    }
                }
            }
        }
    }
    for(int i=0;i<16;i++)for(int l=0;l<=n;l++)for(int a=0;a<=n-l;a++)
    for(int b=0;b<=2;b++)for(int c=0;c+b<=2;c++){
      auto &dst=acc[i][key(l,a,b,c)];if(dst.empty())continue;
      for(int s=0;s<=l+a+b+c;s++)for(int h=0;h<=s;h++)for(int k=0;k<=s-h;k++){
        auto& z=dst[pos(s,h,k)];
        if(z<0)return 3;
        if(z!=0)cout<<i<<' '<<l<<' '<<a<<' '<<b<<' '<<c<<' '<<k<<' '<<s-h-k<<' '<<h<<' '<<z<<'\n';
      }
    }
    cout<<"end\n"<<flush;
 }

 return 0;
}

int main(int argc, char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 if(argc==2 && string_view(argv[1])=="--slots")return slots();
 if(argc!=1)return 2;
 int n,r,mask;
 while(cin>>n>>r>>mask){
    const int m=offset(n+1);
    vector<vector<Poly>> acc(16,vector<Poly>((n+1)*(n+1),Poly(m)));
    while(r--){
        Vec x,y;array<Z,16> coeff;
        for(auto& a:x)cin>>a;
        for(auto& a:y)cin>>a;
        for(auto& a:coeff)cin>>a;
        if(!cin)return 2;
        Poly u(m);
        u[0]=1;
        for(int l=0;l<=n;l++){
            if(l)mul(u,l,x,mask);
            Poly v=u;
            for(int a=0;a<=n-l;a++){
                if(a)mul(v,l+a,y,mask);
                for(int j=0;j<offset(l+a+1);j++)if(v[j]!=0){
                    for(int i=0;i<16;i++)if(coeff[i]!=0)
                        add(acc[i][l*(n+1)+a][j],v[j],coeff[i]);
                }
            }
        }
    }
    for(int i=0;i<16;i++)for(int l=0;l<=n;l++)for(int a=0;a<=n-l;a++)
    for(int s=0;s<=l+a;s++)for(int h=0;h<=s;h++)for(int k=0;k<=s-h;k++){
        auto& z=acc[i][l*(n+1)+a][pos(s,h,k)];
        if(z<0)return 3;
        if(z!=0)cout<<i<<' '<<l<<' '<<a<<' '<<k<<' '<<s-h-k<<' '<<h<<' '<<z<<'\n';
    }
    cout<<"end\n"<<flush;
 }
}
