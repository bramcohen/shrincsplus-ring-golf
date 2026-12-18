"""Two aggregated direct kernels at b=36,40 with the full guard, through degree 78."""
from pack_rank import *
import backward_u12 as bu
import backward_u12_full as bf
def terminal():
 # Only the packed single-cone coefficients are needed. Extend the lane size.
 bu.B=512;bu.MAX=N-1;bu.LOW=(1<<bu.B)-1;bu.MASK=(1<<(N*bu.B))-1
 assert math.comb(1100,N-1)<1<<bu.B
 bu.count.cache_clear()
 rho=np.maximum.reduce([np.array([0,1,*bu.unpack(bu.count((r+1,)))[2:]],dtype=float) for r in range(37,44)]+[np.array([0,1,1]+[0]*(N-3),dtype=float)])
 assert bf.check_sites()
 fees=bf.guard_cost()
 rates=np.array([[math.comb(i,u) for u in range(5)]for i in range(N)])@fees
 seq,_=specs('Uniform12')
 assert seq[8]==seq[9]==seq[10]
 W=np.memmap('pack_rank_32.bin',mode='r',dtype='<f8',shape=(2,16,N,N,N))
 # Aggregate deficiency masks by popcount, fresh labels already carry 1/n!.
 A=np.zeros((5,N,N,N))
 for m in range(16):
  for h in range(2):A[m.bit_count()]+=W[h,m]
 # guard[d,i,n] costs at survivor count i after a deficient block with d missing.
 G=np.zeros((5,N,N))
 G[0,:,:5]=rates
 def advance(g):return np.array([np.convolve(v,rho)[:N] for v in g])
 for d in range(1,5):G[d]=advance(G[d-1])
 def step(G):
  T=np.zeros((N,N))
  for k in range(N):
   for n in range(N-k):
    T[k,n:N-k]+=(A[:,k,n,:k+n+1,None]*G[:,:k+n+1,:N-k-n]).sum(axis=(0,1))
  return T
 G[0]=step(G)
 for d in range(1,5):G[d]=advance(G[d-1])
 T=step(G)
 assert np.min(T)>=0 and np.isfinite(T).all()
 errs=[]
 for r in csv.DictReader(open('wings29.csv')):
  k,j=int(r['centers']),int(r['h'])
  y=float(r['full']);x=T[k,j]
  if not y:assert x==0
  else:errs.append(abs(x/y-1))
 print('Max relative residual vs 30x30 table',max(errs))
 assert max(errs)<1e-9
 print('degree 78','fresh',T[0,-1],'centered',T[-1,0])
 T.astype('<f8').tofile('pack_rank_terminal.bin')
 stats('terminal')
if __name__=='__main__':terminal()
