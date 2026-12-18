using Rates=R[N][N];
Rates rates[36000];
int rank5(int k,int a,int b,int x,int y){
 return C[k+a+b+x+y+4][5]+C[a+b+x+y+3][4]+C[b+x+y+2][3]+C[x+y+1][2]+y;
}
void makeRates(R p,int q){
 for(int y=0;y<=q;y++)for(int z=0;z<=q-y;z++)for(int n=0;n<=q-y-z;n++)for(int m=0;m<=min(2,q-y-z-n);m++){
  auto &dest=rates[ix[y][z][n][m]];
  int r=y+z+n+m;
  if(!r){dest[0][0]=1;continue;}
  auto &src=rates[m?ix[y][z][n][m-1]:n?ix[y][z][n-1][0]:z?ix[y][z-1][0][0]:ix[y-1][0][0][0]];
  R first=m?1.L/512:n?p:z?1.L/2048:0,second=m?1.L/512:n?p:1.L/2048;
  for(int a=0;a<=r;a++)for(int b=0;b<=r-a;b++)dest[a][b]=(a+b<r?src[a][b]:0)+(a?src[a-1][b]*first:0)+(b?src[a][b-1]*second:0);
 }
}
