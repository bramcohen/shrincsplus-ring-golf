from pathlib import Path
e=Path('Uniform2754ChainOrderedProofNativeExact.cpp').read_text()
o=Path('Uniform2753Opening.cpp').read_text()
t=e[:e.index('static Shape shape')]+'''
static Z amounts[29][4][5];
''' +e[e.index('static void costs'):e.index('int main(')]
t=t.replace('static void costs(Input w,ostream& out)', 'static Z costAt(Input w,int c)').replace('for(int c=0;c<4;c++){','{')
t=t[:t.index('                    auto &price=')]+'''                    int rec=min(n,a+x+y+z);
                    int high=min(rec,o+(fine?int(t%3>0)+int(t/3%3>0):2));
                    int med=min(rec,high+int(c==0&&(!fine||t/9)));
                    auto &price=amounts[rec][high][med];
'''+t[t.index('                    mpz_addmul(block'):]
t=t[:t.index('        out<<n')]+'''        return total;
    }
}
'''
o=o[o.index('using Map='):]
o=o[:o.index('void readEnds')]+'''int target;
void prepare(int q){
 for(int rec=0;rec<=q;rec++)for(int h=0;h<=min(3,rec);h++)for(int m=h;m<=min(h+1,rec);m++){
   Z row[29];row[0]=1;
   for(int i=0;i<q;i++)for(int d=i+1;d>0;--d)row[d]+=row[d-1]*(d*(i<h?8:i<m?4:i<rec?2:1));
   Z best=0;
   for(int d=0;d<=q;d++){
    Z v=(row[d]*2*power(134,d)*65536+power(2048,d)-1)/power(2048,d);
    if(v>best)best=v;
   }
   amounts[rec][h][m]=best;
 }
}
''' +o[o.index('Map step('):]
o=o[:o.index('void price()')]+'''void price(){
 prepare(n);
 for(int date=32;date<=33;date++){
  Map combined;
  for(auto w:menu[8])combined[key(w)]=costAt({n,8,w.i,w.k,w.x,w.y,w.z,w.t,w.other?"other":"kept"},date-32);
  for(int b=7;b>=0;b--)combined=step(b,combined,0);
  Z scalar=0;
  for(int k=0;k<=n;k++){
    Z bin;mpz_bin_uiui(bin.get_mpz_t(),n,k);
    scalar+=bin*power(u-1,n-k)*combined.at(key(0,k,0,0,0,0,0));
  }
  Z denom=power(u,n)*power(4096,n)*4*power(16*rad[5],n+1)*65536;
  cout<<n<<" "<<u<<" "<<date<<" "<<scalar<<" "<<denom<<endl;
 }
 for(auto& a:menu)a.clear();
}
'''+o[o.index('int main('):]
o=o.replace('assert(argc>2);','assert(argc>2);hi=atoi(argv[2]);populate(argv[1],string(argv[1])+"/rates28b5");').replace('for(int f=2;f<argc;f++)','for(int f=3;f<argc;f++)')
Path('/tmp/primaryStates/grid.cpp').write_text('#include <sstream>\n#include <unordered_map>\n'+t+o)
