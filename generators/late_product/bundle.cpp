#include <gmpxx.h>
#include <iostream>
#include <string>
#include <array>
#include <vector>
using namespace std;
using Z=mpz_class;
Z power(const Z& a,unsigned b){Z z;mpz_pow_ui(z.get_mpz_t(),a.get_mpz_t(),b);return z;}
Z a[29][29][29][4][29];
int main(int argc,char**argv){
    int block = argc>1 ? stoi(argv[1]) : 2;
    int incoming = argc>2 ? stoi(argv[2]) : 0;
    if(block<0 || block>2 || incoming<0 || incoming>1)return 1;
    int n=28,b,i,o,t,e,l;
    string R,L;
    while(cin>>b>>e>>l>>i>>o>>t>>R>>L){
        if(b!=block||i!=incoming)continue;
        Z r(R,16),z(L,16),T=power(r,n+1);
        for(int k=0;k<=n-e-l;k++){
            int j=k+e+l;
            Z f=z%T;
            z/=T;
            for(int s=0;s<=j;s++){
                a[k][e][l][o*2+(t>0)][s]+=f%r;f/=r;
            }
            if(f!=0)return 2;
        }
        if(z!=0)return 3;
    }
    int mx=0;for(int k=0;k<=n;k++)for(int d=0;d<=n-k;d++){
        int j=k+d;
        Z D=4*power(16*(block<2?255:1445),j+1);
        Z W=0;
        for(int s=0;s<=j;s++)for(int h=0;h<4;h++)for(int e=d;e>=0;e--){
            Z v=((a[k][e][d-e][h][s]<<320)+D-1)/D;
            mx=max(mx,(int)mpz_sizeinbase(v.get_mpz_t(),2));if(v>=(Z(1)<<768))return 4;
            W<<=768;W+=v;
        }
        cout<<k<<" "<<d<<" "<<W.get_str(16)<<"\n";
    }
    cerr<<"maximum "<<mx<<endl;
}
