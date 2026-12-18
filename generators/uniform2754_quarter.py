"""Local quarter/half menu and opening test. SHA-256 supplies deterministic test answers."""
from hashlib import sha256
from itertools import product
from random import Random
from struct import pack
from uniform2754_wire import FTS_NONCE as R
mask=(1<<64)-1
def answer(data,k):
 assert len(data)==64
 a=int.from_bytes(sha256(data).digest(),'little')
 return a%(1<<k)+(((a>>128)&mask)%131<<k)
def ring(p,j,i,e,x,y=0,n=0):
 assert 0<=p<2**48 and 0<=j<2 and 0<=i<256 and 0<=e<=7
 assert n==0 or (j==1 and e==7 and 0<n<R)
 serial=(n<<32)|(j<<26)|(i<<14)|((e+1)<<8)
 return answer((231|(p<<8)|(serial<<64)|(y<<254)|(x<<383)).to_bytes(64,'little'),121)
def chain(p,j,i,a,b,n=0):
 v=[ring(p,j,i,7,a,b,n)]
 for e in reversed(range(7)):v.append(ring(p,j,i,e,v[-1]))
 return tuple(reversed(v))
def root(p,o,x,y):
 h=(5<<8)|((x>>128)<<40)|((y>>128)<<41)
 return answer(pack('<8Q',h,p|(o<<48),x&mask,x>>64&mask,y&mask,y>>64&mask,0,0),120)
def verify(p,o,q,pair,n,d0,d1,s0,s1):
 for j,i,d,s in ((1,4*o+q,d1,s1),(0,2*o+q//2,d0,s0)):
  x=ring(p,j,i,7,*pair,n if j else 0)
  for e in reversed(range(7)):x=ring(p,j,i,e,x)
  for e in reversed(range(d)):s=ring(p,j,i^1,e,s)
  pair=(s,x) if i%2 else (x,s)
 return root(p,o,*pair)
def test():
 rng=Random(2754)
 count=0
 for o,half,owner in ((15,25,616),(31,17,274),(63,15,211)):
  p=rng.randrange(2**42)
  inputs=[tuple(rng.randrange(131<<121) for _ in range(2)) for _ in range(4)]
  Q=[[chain(p,1,4*o+i,*pair,n) for n in range(R)] for i,pair in enumerate(inputs)]
  # Alternate left and right list extensions, forming all newly available pairs.
  def pairs(limit):
   for a in range(limit):
    for b in range(a):yield a,b
    for b in range(a+1):yield b,a
  P=list(pairs(R))[:half]
  H=[[chain(p,0,2*o+i,Q[2*i][a][0],Q[2*i+1][b][0]) for a,b in P]for i in range(2)]
  assert all(len({v[d] for v in menu})==len(menu) for menu in Q+H for d in range(8))
  for k,(l,r) in enumerate(list(pairs(half))[:owner]):
   expected=root(p,o,H[0][l][0],H[1][r][0])
   for q in range(4):
    i,j=divmod(q,2)
    selected=P[(l,r)[i]]
    for d0,d1 in (product(range(8),repeat=2) if k in (0,owner-1) else [(k%8,k//8%8)]):
     s0=H[i^1][(l,r)[i^1]][d0]
     s1=Q[q^1][selected[j^1]][d1]
     assert verify(p,o,q,inputs[q],selected[j],d0,d1,s0,s1)==expected
     count+=1
 print(count,'local openings verified for all three menu sizes')
if __name__=='__main__':test()
