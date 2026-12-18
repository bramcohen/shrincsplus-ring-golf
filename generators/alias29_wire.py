"""Canonical Uniform12 wire model. All byte and digit lists start at the low end."""
from dataclasses import dataclass
from math import prod
from random import Random
from itertools import product
T=108098
CT=(54398,55563)*2
R=(1,)*4+(10,9,10,12,422,509,79,78,79,78,8,1,135)+(131,)*168
SMALL=prod(R)
MERKLE=131<<120
LEAF=131<<119
CHAIN=131<<121
GUARD=135<<121
MATCH=((6,8,9,7,6,5,5),(6,8,9,7,6,5,4,4),(6,9,9,7,6,5,5),(19,8,7,6,4,4,4),(6,9,9,4,4))
def widths(s1,s3):
 assert s1 in (0,1) and s3 in (0,1)
 bits=[7]+list(reversed(MATCH[4][:3+s1+s3]))
 for l,n in enumerate((9,10-s1,9,9-s3)):
  bits.extend([0]+list(reversed(MATCH[l][int(l==3):n-2])))
 assert len(bits)==36 and sum(bits)==206
 return tuple(120-b for b in bits)
def join(xs,rs):
 n=0
 for x,r in reversed(list(zip(xs,rs,strict=True))):
  if not 0<=x<r:raise ValueError('digit out of range')
  n=n*r+x
 return n
def split(x,rs):
 out=[]
 for r in rs:
  x,a=divmod(x,r);out.append(a)
 if x:raise ValueError('nonzero residual')
 return tuple(out)
@dataclass(frozen=True)
class Sig:
 salt:int
 nonces:tuple
 top:int
 rem:tuple
 nodes:tuple
 hi:tuple
 stream:int
def encode(p):
 if len(p.nonces)!=5 or len(p.rem)!=4 or len(p.nodes)!=133 or len(p.hi)!=36:raise ValueError('shape')
 low,high=split(p.salt,(2**88,16))
 mid=sum(((x>>120)&1)<<i for i,x in enumerate(p.nodes))
 a=(0,)*4+p.nonces+(p.top>>80,)+tuple(v>>104 for v in p.rem)+(mid>>130,0)+tuple(v>>121 for v in p.nodes)+p.hi
 b=join(a,R)
 prefix=join(tuple(v%2**120 for v in p.nodes)+(p.stream,high,(mid>>128)%4)+tuple(v%2**104 for v in p.rem)+(p.top%2**80,low,mid%2**128),PREFIX)
 return prefix.to_bytes(2599,'little')+b.to_bytes(156,'little')
PREFIX=(2**120,)*133+(2**4114,16,4)+(2**104,)*4+(2**80,2**88,2**128)
def decode(raw):
 if len(raw)!=2755:raise ValueError('size')
 d=split(int.from_bytes(raw[2599:],'little'),R)
 n=int.from_bytes(raw[:2599],'little')
 def take(i,b):return (n>>i)%(1<<b)
 mid=take(20664,128)+(take(20078,2)<<128)+(d[14]<<130)
 nodes=tuple(take(120*i,120)+(((mid>>i)&1)<<120)+(d[16+i]<<121)for i in range(133))
 rem=tuple(take(20080+104*i,104)+(d[10+i]<<104)for i in range(4))
 return Sig(take(20576,88)+(take(20074,4)<<88),d[4:9],take(20496,80)+(d[9]<<80),rem,nodes,d[149:],take(15960,4114))
def carriers(p,target,carry,pk,current):
 if not 0<=target<T or len(carry)!=4 or not 0<=pk<5 or not 0<=current<MERKLE:raise ValueError('context')
 u=p.top*T+target
 if (u*5<<19)>=MERKLE:raise ValueError('top overflow')
 rem=(pk-(current>>19))%5
 top=((5*u+rem)<<19)+current%2**19
 if top>=MERKLE:raise ValueError('partial final group')
 out=[]
 for x,k,c in zip(p.rem,CT,carry,strict=True):
  if not 0<=c<k or x*k+c>=LEAF:raise ValueError('leaf overflow')
  out.append(x*k+c)
 return top,tuple(out)
def test():
 assert prod(PREFIX)==2**(2599*8) and 2**1240<SMALL<2**1248
 assert (MERKLE>>19)%5==2
 assert MERKLE<=5*2**19*T*509*2**80
 for c,b in zip(CT,R[10:14]):assert LEAF<=c*b*2**104
 assert LEAF==131*2**119
 for a,b in product(range(2),repeat=2):
  ws=widths(a,b);assert sum(ws)==4114
  print(a,b,sum(ws),len(ws))
 rng=Random(924)
 for i in range(1000):
  n=(0,SMALL-1)[i] if i<2 else rng.randrange(SMALL)
  pre=(bytes(2599),b'\xff'*2599)[i] if i<2 else rng.randbytes(2599)
  raw=pre+n.to_bytes(156,'little');p=decode(raw)
  assert encode(p)==raw
  assert p.nodes[0]<GUARD and max(p.nodes[1:])<CHAIN
 for raw in (bytes(2599)+SMALL.to_bytes(156,'little'),b'\xff'*2755,bytes(2754),bytes(2756)):
  try:decode(raw)
  except ValueError:continue
  raise AssertionError()
 from dataclasses import replace
 p=decode(bytes(2755))
 topmax=MERKLE//(5<<19)
 good=bad=0
 for u in [0,topmax-1,topmax,topmax+1]:
  for x in [0,2**19-1,MERKLE-1]:
   for rem in range(5):
    high,z=divmod(u,T);v=replace(p,top=high)
    pk=((x>>19)+rem)%5
    y=((5*u+rem)<<19)+x%2**19
    try:t,_=carriers(decode(encode(v)),z,(0,)*4,pk,x)
    except ValueError:assert y>=MERKLE;bad+=1
    else:assert t==y<MERKLE;good+=1
 assert (good,bad)==(36,24)
 for i,k in enumerate(CT):
  for n in (0,1,LEAF-1,LEAF,LEAF+1):
   a,c=divmod(n,k);v=[0]*4;v[i]=a;w=[0]*4;w[i]=c
   try:_,leaves=carriers(decode(encode(replace(p,rem=tuple(v)))),0,w,0,0)
   except ValueError:assert n>=LEAF
   else:assert leaves[i]==n<LEAF
 print('60 top contexts and 20 leaf boundaries checked')
 print('1000 canonical byte strings and four malformed inputs checked')
if __name__=='__main__':test()
