// One scalar sweep per anchor. All arithmetic bounds are checked.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Z = unsigned __int128;
using namespace std;
string decimal(Z x) {
    string s;
    do { s.push_back('0'+x%10); x/=10; } while (x);
    reverse(s.begin(),s.end());
    return s;
}
int main() {
    ios::sync_with_stdio(false);
    int L,D,bits,work,shift;
    while (cin>>L>>D>>bits>>work>>shift) {
        assert(7<=L && L<=36 && D>0 && bits<=work && work<=85 && 0<=shift && shift<=32);
        vector<vector<unsigned>> units(11,vector<unsigned>(2049));
        for(auto& r:units) for(auto& x:r) { cin>>x; assert(x<(1u<<24)); }
        vector<int> j(2048), start(2048), lo(2048);
        vector<uint64_t> a(2048),b(2048);
        for(int e=0;e<2048;++e) {
            cin>>j[e]>>start[e]>>a[e]>>b[e];
            assert(cin && 0<=j[e] && j[e]<=10 && 0<=start[e] && start[e]<=e);
            assert(Z(a[e])+Z(b[e])*((1u<<24)-1) <= Z(1)<<(shift+10));
        }
        int needed=0;
        for (int g:{L-1,L}) {
            vector<vector<Z>> sums(2048);
            for(int e=0;e<2048;++e) {
                lo[e]=max(0,start[e]-g);
                sums[e].resize(e-lo[e]+1);
            }
            for(int y=0;y<2048;y+=D) {
                for(int e=0;e<min(2048,y+D);++e) {
                    int c=lo[e];
                    Z factor=Z(a[e])+Z(b[e])*units[j[e]][(y+2049-e)%2049];
                    Z acc=0;
                    for(int r=c;r<e;++r) {
                        Z x=sums[r][max(0,c-lo[r])]+(r==0?(Z(1)<<bits):0);
                        while (needed<work && x>=(Z(1)<<needed)) ++needed;
                        assert(x<(Z(1)<<work));
                        Z fee=(factor*x+((Z(1)<<shift)-1))>>shift;
                        assert(fee<(Z(1)<<(work+10)));
                        acc+=fee;
                        sums[e][r-c+1]=acc;
                    }
                    if(e>=y) cout<<decimal(acc+(e==0?(Z(1)<<bits):0))<<' ';
                }
            }
            cout<<'\n';
        }
        cerr<<needed<<'\n';
    }
}
