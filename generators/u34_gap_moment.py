"""Audit replay and extract all-prefix activation moments. No changes to the shared prefix generator."""
from u34_gap_screen import *
from csv import writer
import deep_alias as da
from math import isclose
for x in (da,deep_shapes):
 x.K=28;x.MASK=(1<<(29*x.B))-1
C=da.table(0,0)
high=[sum(v[k]/1024**j for j,v in enumerate(C) if k+j>=11) for k in range(29)]
def read(src):
 for row,line in zip(rows,open(src)):
  r=list(map(float,line.split()))
  assert len(r)==977 and row[:2]==r[:2]
  assert all(isclose(x,y,rel_tol=1e-10)for x,y in zip(row,r))
  u,q=map(int,row[:2])
  for t in range(13,45):
   f=r[49+(t-13)*29:][:29]
   assert isclose(f[0],r[4+t],rel_tol=1e-10)
   assert all(0<=x<=f[0]*cost(q,k)*1.000000001 for k,x in enumerate(f))
   if t<19:continue
   yield u,q,t,2*sum(x*c for x,c in zip(f,high)),f
if __name__=='__main__':
 a=writer(sys.stdout,lineterminator='\n')
 a.writerow(['width','q','t','tail_uG']+['A'+str(i)for i in range(29)])
 for u,q,t,v,f in read(sys.argv[1]):a.writerow([u,q,t,v,*f])
