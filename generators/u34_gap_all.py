"""Early frontiers. Input paired files from u34_gap_early.py and u34_gap_cohort.py respectively."""
from u34_gap_moment import *
from fractions import Fraction
def init_scale(u,t):
 L=1<<t
 return max(Fraction(1),Fraction(2048*((u*L+2048)//2049-L//2049),L*(u-1))if u*L>1024 else Fraction(0))
def read_all(early,late):
 for row,er,lr in zip(rows,open(early),open(late),strict=True):
  e,r=map(lambda v:list(map(float,v.split())),(er,lr))
  assert len(e)==397 and len(r)==977 and row[:2]==r[:2]==e[:2]
  assert all(isclose(x,y,rel_tol=1e-10)for x,y in zip(row,r))
  assert all(isclose(x,y,rel_tol=1e-10)for x,y in zip(row[5:17],e[5:17]))
  u,q=map(int,row[:2]);allf=e[49:]+r[49:]
  for t in range(1,45):
   f=allf[(t-1)*29:][:29]
   assert isclose(f[0],r[4+t],rel_tol=1e-10)
   assert all(0<=x<=f[0]*cost(q,k)*1.000000001 for k,x in enumerate(f))
   g=float(max(init_scale(u,h)for h in range(t,46)))
   f=[v*g**k for k,v in enumerate(f)]
   yield u,q,t,2*sum(x*c for x,c in zip(f,high)),f
if __name__=='__main__':
 a=writer(sys.stdout,lineterminator='\n')
 a.writerow(['width','q','t','tail_uG']+['A'+str(i)for i in range(29)])
 for u,q,t,v,f in read_all(*sys.argv[1:]):a.writerow([u,q,t,v,*f])
