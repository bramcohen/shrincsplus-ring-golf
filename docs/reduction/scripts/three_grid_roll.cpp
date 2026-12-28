// Positive suffix roll. Python supplies binary64 ceilings of rational inputs.
#include <algorithm>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
#pragma STDC FENV_ACCESS ON
using namespace std;

constexpr int R = 30;
double choose[R][R], fac[R], third[R];
int id(int k, int a, int x, int y, int z) {
    return (((k*R+a)*R+x)*R+y)*R+z;
}
struct Shift { int offset; double price; };
struct Term { int32_t a,b,c,d; double mass; };
static_assert(sizeof(Term)==24);
template<class T> void read_value(T& t) {
    if (!cin.read(reinterpret_cast<char*>(&t),sizeof(t))) exit(3);
}
vector<Term> read_terms() {
    uint32_t n;
    read_value(n);
    vector<Term> terms(n);
    if (!cin.read(reinterpret_cast<char*>(terms.data()),sizeof(Term)*n)) exit(4);
    return terms;
}
int main() {
    static_assert(numeric_limits<double>::is_iec559);
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    if (fesetround(FE_UPWARD)) return 1;
    volatile double one=1.0, tiny=0x1p-54;
    if (!(one+tiny>one) || !(numeric_limits<double>::min()*tiny>0)) return 2;
    int32_t H,b;
    read_value(H); read_value(b);
    if (H<1 || H>=R || b<4 || b>32 || b%4) return 5;
    for(int n=0;n<=H;++n) {
        fac[n]=n ? n*fac[n-1] : 1;
        third[n]=n ? third[n-1]/3 : 1;
        choose[n][0]=1;
        for(int k=1;k<=n;++k) choose[n][k]=choose[n-1][k]+choose[n-1][k-1];
    }
    const bool last=b==32;
    vector<double> out((H+1)*R*R*R*R);
    vector<Term> marks[R][16];
    for(auto [n,mask,m,packed,weight]:read_terms())
        marks[n][mask].push_back({m,packed/R,packed%R,0,weight});
    for(int i=0;i<=H;++i) {
        auto tail=read_terms(), supply=read_terms();
        if(tail.empty() || supply.empty()) continue;
        vector<double> shifts(R*R*R*R), local(R*R*R*R);
        for(auto [A,B,C,D,price]:tail) {
            for(int j=0;j<=B;++j) for(int u=0;u<=C;++u) for(int v=0;v<=D;++v) {
                int h=j+u+v;
                int x=last ? A+B-j : A, y=last ? 0 : B-j, z=C+D-u-v;
                shifts[id(0,h,x,y,z)] += price*choose[B][j]*choose[C][u]*choose[D][v]*fac[h]*third[v];
            }
        }
        vector<Shift> by[R];
        for(int h=0;h<=H;++h)
            for(int n=0;n<=H;++n)
                for(int x=0;x<=n;++x)
                    for(int y=0;y<=n-x;++y) {
                        int z=n-x-y;
                        double pay=shifts[id(0,h,x,y,z)];
                        if(pay) by[h].push_back({id(0,0,x,y,z),pay});
                    }
        for(auto [k,a,mask,unused,rank]:supply) {
            int n=k+a, dep=n-i;
            for(auto [m,e,r,zero,p]:marks[n][mask]) {
                double w=p*rank;
                for(int h=0;h<=dep;++h)
                    local[id(0,r+h,k,a+e,m-e)] += ldexp(w*choose[dep][h],-(last?8:9)*h);
            }
        }
        for(int h=0;h<=H;++h) {
            if(by[h].empty()) continue;
            size_t prefix[R]={};
            for(int n=0,ix=0;n<=H;++n) {
                while(ix<int(by[h].size())) {
                    int offset=by[h][ix].offset;
                    if(offset/(R*R)+offset/R%R+offset%R>n) break;
                    ++ix;
                }
                prefix[n]=ix;
            }
            for(int k=0;k<=H;++k) for(int a=0;a<=H-k;++a) for(int g=0;g<=H-k-a;++g) {
                double w=local[id(0,h,k,a,g)];
                if(!w) continue;
                double* dest=out.data()+id(k,a,g,0,0);
                for(size_t j=0;j<prefix[H-k-a-g];++j) {
                    auto [offset,price]=by[h][j];
                    dest[offset] += price*w;
                }
            }
        }
    }
    for(int k=0;k<=H;++k) for(int a=0;a<=H-k;++a)
        for(int x=0;x<=H-k-a;++x) for(int y=0;y<=H-k-a-x;++y)
            for(int z=0;z<=H-k-a-x-y;++z) {
                double v=out[id(k,a,x,y,z)];
                if(!isfinite(v)) return 6;
                cout.write(reinterpret_cast<const char*>(&v),sizeof(v));
            }
}
