from Uniform2753GridSharing import profiles
from pathlib import Path
from fractions import Fraction
import sys,csv
base=Path('/tmp/primaryStates')
vs={}
for line in (base/'factors.in').read_text().splitlines():
 q,u,i,*seq=map(int,line.split())
 vs[q,u,i+31]=seq
print('q,width,date,forecast,compressed,ratio')
for line in (base/'scaledset.out').read_text().splitlines():
 q,u,j,x,d=map(int,line.split())
 p=vs[q,u,j]
 rows=list(profiles((base/f'maxima/prof_{u}_{q}').read_text().splitlines(),j,u,q,1))
 expected=sum(m*max((s*2*p[r]+2048**r-1)//2048**r for r,s in enumerate(v)) for m,v in rows)/65536
 print(q,u,j,expected,x/d,(x/d)/expected,sep=',')
