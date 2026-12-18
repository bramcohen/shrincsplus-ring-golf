from pathlib import Path
from fractions import Fraction
from zipfile import ZipFile
import math,sys
base=Path('/tmp/primaryStates')
with ZipFile('Uniform2753GridData.zip') as z, open(base/'factors.in','w') as out:
 for q in range(7,29):
  for u in (16,32,64):
   for line in z.read(f'unpruned_{u}_{q}').decode().splitlines():
    _,_,t,*vals=line.split()
    if int(t) not in (33,34):continue
    cell=[float(Fraction(x))*134**d for d,x in enumerate(vals)]
    vs=[math.ceil(65536*134**d/max(1e-14,x/max(cell))**.8) for d,x in enumerate(cell)]
    print(q,u,int(t)-32,*vs,file=out)
s=(base/'grid.cpp').read_text()
s=s.replace('void prepare(int q){','Z V[29][65][3][29];\nvoid prepare(int q,int p){').replace('power(134,d)*65536','V[n][u][p][d]').replace(' prepare(n);','').replace('  Map combined;','  prepare(n,date-31);Map combined;')
s=s.replace('assert(argc>2);','''assert(argc>2);
 ifstream vs(string(argv[1])+"/factors.in");
 int nq,nu,nd;
 while(vs>>nq>>nu>>nd)for(int d=0;d<=nq;d++)vs>>V[nq][nu][nd][d];
 assert(V[28][64][2][28]>0);''')
(base/'scaled.cpp').write_text(s)
