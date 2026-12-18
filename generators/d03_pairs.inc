 int n;cin>>n;
 while(n--){
  R u;cin>>u; u/=1020;
  R hit[7],b=0;
  for(int i=0;i<7;i++){cin>>hit[i];hit[i]/=1020;if(i)b+=hit[i];}
  for(int k=0;k<N;k++,u*=1-hit[0]){
   R x=u;
   for(int z=0;k+z<N;z++,x*=1-b/256){
    R m=x;
    for(int l=0;k+z+l<N;l++,m*=1-b/2048){
     auto &t=tail[k][z][l];t.m+=m;t.s+=m*(1-(hit[2]+hit[5])/2);
    }
   }
  }
 }
}
using T=R[N][N][N];
T K[6][2][2][2];
void combine(R fee){
 fill_n((R*)K,sizeof(K)/sizeof(R),0.L);
 for(int a=0;a<6;a++)for(int mask=0;mask<16;mask+=1<<max(0,4-a))for(int out=0;out<2;out++){
  int h=2*__builtin_popcount(mask),d=mask*2+out;
  auto &L=K[a][mask&1][out][!!mask];
  for(int k=0;k<N;k++)for(int r=h;r+k<N;r++){
   R u=h?0.25L:1.L;
   for(int t=0;t<h;t++)u*=r-t;
   for(int i=0;i<=k+r-h/2;i++){
    auto b=kernel[a][d][k][r-h][i].m;
    L[k][r][i]+=max(0.L,b)*u;
   }
  }
 }
}
int ix[N][N][N][N];
struct State{R v[36000][8];};
State A[2][2],B;
array<R,3> price(int layer,int q){
 const int u=16<<layer;
 fill_n((R*)A,sizeof(A)/sizeof(R),0.L);
 for(int k=0;k<=q;k++)A[0][0].v[ix[k][0][0][0]][0]=C[q][k]*powl(1.L/u,k)*powl(1-1.L/u,q-k);
 for(int j=0;j<11;j++){
  auto &L=K[j==0?0:j==1?1+layer:j<8?4:5];
  R rate=0;
  for(int t=max(7-layer,4*j);t<4*j+4;t++){
   long long D=1LL<<t;
   rate=max(rate,((u*D+2048)/2049-D/2049)/(2.L*D*(u-1)));
  }
  if(j>=3)rate=max(rate,1.L/4096);
  R alpha=1.L/2048;
  R P[N][N]={};
  for(int n=0;n<=q;n++)for(int i=0;i<=n;i++)P[n][i]=C[n][i]*powl(rate,i);
  static State next[2][2];
  fill_n((R*)next,sizeof(next)/sizeof(R),0.L);
  for(int e=0;e<2;e++)for(int done=0;done<2;done++){
   fill_n((R*)&B,sizeof(B)/sizeof(R),0.L);
   for(int k=0;k<=q;k++)for(int x=0;x<=q-k;x++)for(int y=0;y<=q-k-x;y++){
    int l=q-k-x-y;
    for(int z=0;z<=l;z++)for(int tag=0;tag<8;tag++){
     R v=A[e][done].v[ix[k][x][y][z]][tag];if(!v)continue;
     int n=l-z,recent=y+z;
     int marked=__builtin_popcount(tag>>1);
     for(int h=0;h<=recent;h++){
      R w=0;
      for(int f=0;f<=min(marked,h);f++)w+=C[marked][f]*C[recent-marked][h-f]*(1<<(2*f));
      w*=powl(alpha,h);
      for(int i=0;i<=n;i++){
       int rem=min(y,q-k-x-i-h), newtag=(tag&1)|(rem?(tag&2):0);
       B.v[ix[k][i+h][x][rem]][newtag]+=v*w*P[n][i];
      }
     }
    }
   }
   for(int k=0;k<=q;k++)for(int r=0;r+k<=q;r++)for(int x=0;x<=q-k-r;x++)for(int y=0;y<=q-k-r-x;y++){
    for(int tag=0;tag<4;tag++){R t=B.v[ix[k][r][x][y]][tag];if(!t)continue;
    for(int out=0;out<2;out++)for(int hit=e;hit<2;hit++)
     for(int i=0;i<=k+r;i++)next[out][done|hit].v[ix[i][k+r-i][x][y]][2*tag+hit]+=t*L[e][out][hit][k][r][i];}
   }
  }
  copy_n((R*)next,sizeof(next)/sizeof(R),(R*)A);
 }
 array<R,3> ans{};
 for(int k=0;k<=q;k++)for(int x=0;x<=q-k;x++)for(int y=0;y<=q-k-x;y++)for(int z=0;z<=q-k-x-y;z++){
  int l=q-k-x-y-z;
  for(int tag=0;tag<8;tag++){
   int marked=(tag>>2), newer=(tag>>1)&1;
   if((newer&&!y)||(marked&&!z))continue;
   auto base=tail[k][z+newer*y][l];
   if(newer){
    base.m=2*base.m-tail[k][z+y-1][l].m;
    base.s=2*base.s-tail[k][z+y-1][l].s;
   }
   int n=ix[k][x][y][z];
   ans[0]+=A[0][0].v[n][tag]*base.m;
   ans[1]+=A[0][1].v[n][tag]*base.m;
   R fee=(4*z*(z-1)+4*z*l+l*(l-1)+marked*(24*(z-1)+12*l))/4194304.L;
   for(int d=0;d<2;d++)ans[2]+=A[1][d].v[n][tag]*base.s*fee;
  }
 }
 return ans;
}
int main(){
 int n=0;
 for(int k=0;k<N;k++)for(int x=0;x+k<N;x++)for(int y=0;x+y+k<N;y++)for(int z=0;x+y+z+k<N;z++)ix[k][x][y][z]=n++;
 assert(n<=36000);
 tables();
 cout<<setprecision(17);
 int i,q;R scale;
 combine(1);
 while(cin>>i>>q>>scale){
  auto a=price(i,q);
  cout<<(16<<i)<<' '<<q;
  for(R t:a)cout<<' '<<t*scale*1e6;
  cout<<endl;
 }
}
