#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <array>
#include <map>
#include <cassert>
using namespace std;
using Z=mpz_class;
using Linear=array<unsigned,2>;
struct Term {
    Z scale;
    Linear center,lo,hi;
    unsigned early,late;
    vector<Linear> extra;
};
Z power(const Z& a,unsigned b){Z z;mpz_pow_ui(z.get_mpz_t(),a.get_mpz_t(),b);return z;}
Z val(Linear a,const Z& r){return a[0]+r*a[1];}
Z slab(const vector<Term>& v,int e,int l,int degree,const Z& R,const Z& T) {
    map<Z,Z> weights;
    for(auto& a:v){
        if(a.early>e||a.late>l)continue;
        Z w=a.scale;
        for(int h=0;h<a.early;h++)w*=e-h;
        for(int h=0;h<a.late;h++)w*=l-h;
        for(auto g:a.extra)w*=val(g,R);
        w*=power(val(a.lo,R),e-a.early);
        w*=power(val(a.hi,R),l-a.late);
        if(w!=0)weights[val(a.center,R)]+=w;
    }
    vector<Z> coeffs(degree+1);
    for(auto& [x,w]:weights) {
        if(w==0)continue;
        for(int k=0;k<=degree;k++){
            coeffs[k]+=w;
            if(k<degree)w*=x;
        }
    }
    Z z=0;
    for(int k=degree;k>=0;k--){z*=T;z+=coeffs[k];}
    return z;
}
int main(){
    int n,b,i,o,t,length;
    while(cin>>n>>b>>i>>o>>t>>length){
        vector<Term> v(length);
        for(auto& a:v){
            unsigned count;
            cin>>a.scale>>a.center[0]>>a.center[1]>>a.lo[0]>>a.lo[1]>>a.hi[0]>>a.hi[1]>>a.early>>a.late>>count;
            a.extra.resize(count);
            for(auto& g:a.extra)cin>>g[0]>>g[1];
        }
        assert(cin);
        for(int e=0;e<=(b?n:0);e++)for(int l=0;l<=(b?n-e:0);l++){
            if(b==3) {
                Z r=Z(1)<<544;
                Z z=slab(v,e,l,n-e-l,r,power(r,29));
                assert(z>=0 && z<power(r,29*(n-e-l+1)));
                cout<<e<<" "<<l<<" "<<i<<" "<<o<<" "<<t<<" "<<z.get_str(16)<<"\n";
                continue;
            }
            Z r=slab(v,e,l,n-e-l,1,1)+1;
            assert(r>=1);
            if(r==1)continue;
            Z z=slab(v,e,l,n-e-l,r,power(r,n+1));
            assert(z>0);
            cout<<b<<" "<<e<<" "<<l<<" "<<i<<" "<<o<<" "<<t<<" "<<r.get_str(16)<<" "<<z.get_str(16)<<"\n";
        }
    }
}
