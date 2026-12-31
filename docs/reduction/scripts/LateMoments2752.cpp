// Compare exact signed geometric sums and a single final Horner fold.
#include <gmpxx.h>
#include <cassert>
#include <ctime>
#include <iostream>
#include <vector>
using namespace std;
struct Term { mpz_class h,c; int inside; };
int main(){
  int L,n;
  mpz_class R;
  cin >> hex >> R >> dec >> L >> n;
  assert(cin && R>1 && L>=0 && L<=28);
  vector<Term> v(n);
  for(auto &p:v) cin>>hex>>p.h>>p.c>>dec>>p.inside;
  assert(cin);
  mpz_class T;
  mpz_pow_ui(T.get_mpz_t(),R.get_mpz_t(),29);
  mpz_class old[2],res[2];
  auto t=clock();
  for(auto &p:v){
    mpz_class x=p.c*T, s=1;
    if(x>1){
      mpz_pow_ui(s.get_mpz_t(),x.get_mpz_t(),L+1);
      s=(s-1)/(x-1);
    }else if(x==1) s=L+1;
    old[p.inside]+=p.h*s;
  }
  auto u=clock();
  for(int i=0;i<=1;++i){
    vector<mpz_class> m(L+1);
    for(auto &p:v) if(p.inside==i){
      mpz_class a=p.h;
      m[0]+=a;
      if(p.c!=0) for(int k=1;k<=L;++k){
        a*=p.c;
        m[k]+=a;
      }
    }
    res[i]=m[L];
    for(int k=L-1;k>=0;--k) res[i]=res[i]*T+m[k];
    assert(res[i]==old[i]);
  }
  auto end=clock();
  cout<<n<<" "<<hex<<res[0]<<" "<<res[1]<<"\n";
  cerr<<double(u-t)/CLOCKS_PER_SEC<<" "<<double(end-u)/CLOCKS_PER_SEC<<"\n";
}
