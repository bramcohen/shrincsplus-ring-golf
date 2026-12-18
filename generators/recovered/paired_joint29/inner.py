"""Reproduce immediate paired repairs with two boundary flags, one raw moment."""
from pathlib import Path
import sys,subprocess
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=True)
p=Path('population_table.py').read_text().replace('size,4','size,6').replace('v[:,2]+=','v[:,2 if j<2 else 4]+=').replace('v[:,3]+=','v[:,3 if j<2 else 5]+=')
p=p.replace('def signed(spec,start,boost):','def signed(spec,start,boost,free,mask):')
p=p.replace('  z=f**m',"""  z=f**m
  # Ordinary axes have zero value at -1, grants use the full axis there.
  last_axis=locals().get('last',3)
  for j in range(4):
   z=np.concatenate((np.take(z,[-1],axis=j) if j>last_axis else np.take(z,[0],axis=j)*0,z),axis=j)
  for j in range(4):
   if free>>j&1:z=np.take(z,[-1],axis=j)-z""").replace('axis=i,prepend=0,append=0','axis=i,append=0')
p=p.replace('assert sum(x for x,y in ans.values())==0','assert sum(x for x,y in ans.values())==(r if free==(1<<(last_axis+1))-1 else 0)')
p=p.replace(' for j in range(start,4):',' old=np.zeros((size,2),dtype=np.int64)\n extra=[]\n for j in range(start,4):').replace(' coeff=[]','''  if mask>>j&1:extra.append(v[:,2:4]+v[:,4:]-old+np.array([16*r,0])-((not extra)*16*test(j,j+1))[:,None]*np.array([1,0]))
  old[:]=v[:,2:4]+v[:,4:]
 if extra:v=np.column_stack([v]+extra)
 coeff=[]''')
exec(p.split('def run():')[0])
seq,h=specs('Uniform12')
with (out/'pairs.in').open('w') as f:
 for i,start in [(0,4),(1,3),(1,2),(1,1),(2,0),(8,0)]:
  spec=seq[i];r=sum(spec[2])
  for mask in range(0,16,1<<start):
   for outflag in range(2):
    d=mask>>1|outflag<<3
    terms=signed(spec,start,2,d,mask)
    print(len(terms),r,file=f)
    for t in terms:print(*t,file=f)
 hits=np.loadtxt('route_hits.txt',dtype=int)
 print(len(hits),file=f)
 for v in hits:print(*v,file=f)
 scales={}
 for filename in ["rootmoment/inactive_scale.txt","rootflowcert/scale.txt"]:
  for i,n,num,den in re.findall(r'\((\d+), (\d+),\s*(\d+)\s*/\s*(\d+)\)',(Path('..')/filename).read_text()):
   scales[int(i),int(n)]=Fraction(int(num),int(den))
 assert len(scales)==84
 for (i,n),x in sorted(scales.items()):print(i,n,float(x),file=f)
s=Path('d03_pairs.inc').read_text()
a=s.index('using T='); b=s.index('int ix[')
s=s[:a]+Path('d03_rates.inc').read_text()+s[b:]
s=s.replace('State A[2][2],B;', 'State A[2][2];R B[238000][4];')
a=s.index('  R alpha');b=s.index('  static State',a)
s=s[:a]+'''  makeRates(rate,q);
'''+s[b:]
a=s.index('   fill_n((R*)&B');b=s.index('  copy_n((R*)next',a)
s=s[:a]+'''   fill_n((R*)B,C[q+5][5]*4,0.L);
   for(int k=0;k<=q;k++)for(int x=0;x<=q-k;x++)for(int y=0;y<=q-k-x;y++){
    int l=q-k-x-y;
    for(int z=0;z<=l;z++)for(int tag=0;tag<8;tag++){
     R v=A[e][done].v[ix[k][x][y][z]][tag];if(!v)continue;
     int marked=__builtin_popcount(tag>>1), newer=(tag>>1)&1;
     auto &w=rates[ix[newer?0:y][z-(tag>>2)+newer*(y-1)][l-z][marked]];
     for(int a=0;a<=l+newer*y;a++)for(int b=0;b<=l+y-a;b++){
      int rem=min(y,q-k-x-a-b), newtag=(tag&1)|(rem?(tag&2):0);
      B[rank5(k,a,b,x,rem)][newtag]+=v*w[a][b];
     }
    }
   }
   for(int k=0;k<=q;k++)for(int a=0;a<=q-k;a++)for(int b=0;b<=q-k-a;b++)
   for(int x=0;x<=q-k-a-b;x++)for(int y=0;y<=q-k-a-b-x;y++){
    for(int tag=0;tag<4;tag++){
     R t=B[rank5(k,a,b,x,y)][tag];if(!t)continue;
     for(int out=0;out<2;out++)for(int hit=e;hit<2;hit++)
      for(int i=0;i<=k+a+b;i++)next[out][done|hit].v[ix[i][k+a+b-i][x][y]][2*tag+hit]+=t*L[e][out][hit][ix[k][a][b][0]+i];
    }
   }
  }
'''+s[b:]
s=s.replace(' combine(1);','').replace(' tables();',' for(int j=0;j<=33;j++){C[j][0]=1;for(int h=1;h<=j;h++)C[j][h]=C[j-1][h-1]+C[j-1][h];}\n tables();')
s=s.replace('int ix[N][N][N][N];','')
s=s.replace('ix[k][a][b][0]+i','ik[k][a][b]+i').replace(' assert(n<=36000);',' assert(n<=36000); int pos=0;for(int k=0;k<N;k++)for(int a=0;a+k<N;a++)for(int b=0;b+a+k<N;b++){ik[k][a][b]=pos;pos+=1+k+a+b;} assert(pos<=120000);')
s=s.replace('R B[238000]', 'R B[238000]')
a=s.index("  for(int k=0;k<N;k++,u*=1-hit[0])")
b=s.index(" }\n}\n",a)
s=s[:b]+s[a:b].replace("u*=1-hit[0]","u2*=1-hit[0]").replace("R x=u;","R x=u2;").replace("b/256","b/512").replace("tail[","tight[")+s[b:]
s=s.replace("  for(int k=0;k<N;k++,u*=", "  R u2=u;\n  for(int k=0;k<N;k++,u*=").replace("auto base=tail[k][z+newer*y][l];","auto base=(newer||marked)?tail[k][z+newer*y][l]:tight[k][z][l];")
(out/'d03_split.cpp').write_text(Path('d03_split.inc').read_text()+s)
subprocess.run(['clang++','-O3','-std=c++17',str(out/'d03_split.cpp'),'-o',str(out/'split')],check=True)
with (out/'pairs.in').open() as inp:subprocess.run([str(out/'split')],stdin=inp,check=True)
