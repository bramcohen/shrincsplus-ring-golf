"""Uniform12 2754-byte candidate. Change FTS_NONCE, FTS_BITS and FTS_TIP together.
All lists and byte strings start at the low end. HT and leaf carriers are unchanged. The top uses the new T.
"""
from dataclasses import replace
from itertools import product
from math import prod, log2
from random import Random
import alias29_wire as old
from alias29_wire import Sig, CT, MERKLE, LEAF, CHAIN, GUARD, join, split

K = 4379
T = (2**50//(39*135*255**3))*(2**63//255**6)//K
TOP = ((131<<21)+5*T-1)//(5*T)
assert K%29==0 and T==98791 and TOP==557
FTS_NONCE = 5
FTS_BITS = (7,9,9,4,4)
FTS_TIP = 8
MATCH = old.MATCH[:4] + (FTS_BITS,)
STREAM = 4114 + 7 + sum(old.MATCH[4][:3]) - FTS_TIP - sum(FTS_BITS[:3])
SIZE = 2754

def widths(s1,s3):
    if s1 not in (0,1) or s3 not in (0,1):
        raise ValueError('shallow flag')
    n=3+s1+s3
    ws=(120-FTS_TIP,)+tuple(120-b for b in reversed(FTS_BITS[:n]))+old.widths(s1,s3)[1+n:]
    if len(ws)!=36 or sum(ws)!=STREAM or min(ws)<0 or max(ws)>120:
        raise ValueError('inconsistent path widths')
    return ws

for flags in product(range(2),repeat=2):
    widths(*flags)

# Use as many intermediate bits as needed to end on a byte boundary.
MID=(2+4114-STREAM)%8
LAST=128 if MID<=5 else 120
PREFIX=(1<<120,)*133+(1<<STREAM,16,1<<MID)+(1<<104,)*4+(1<<80,1<<88,1<<LAST)
R=old.R[:8]+(FTS_NONCE,TOP)+old.R[10:14]+(1<<(133-LAST-MID),)+old.R[15:]
N=(prod(PREFIX).bit_length()-1)//8
SMALL=prod(R)
if not (0<SMALL<=1<<(8*(SIZE-N))):
    raise ValueError('mixed-radix tail exceeds wire size')

def encode(p):
    if tuple(map(len,(p.nonces,p.rem,p.nodes,p.hi)))!=(5,4,133,36):
        raise ValueError('shape')
    low,high=split(p.salt,(1<<88,16))
    mid=sum(((x>>120)&1)<<i for i,x in enumerate(p.nodes))
    a=(0,)*4+p.nonces+(p.top>>80,)+tuple(v>>104 for v in p.rem)+(mid>>(LAST+MID),0)
    tail=join(a+tuple(v>>121 for v in p.nodes)+p.hi,R)
    fields=tuple(v%(1<<120) for v in p.nodes)+(p.stream,high,(mid>>LAST)%(1<<MID))
    fields+=tuple(v%(1<<104) for v in p.rem)+(p.top%(1<<80),low,mid%(1<<LAST))
    return join(fields,PREFIX).to_bytes(N,'little')+tail.to_bytes(SIZE-N,'little')

def decode(raw):
    if len(raw)!=SIZE:
        raise ValueError('size')
    d=split(int.from_bytes(raw[N:],'little'),R)
    pre=split(int.from_bytes(raw[:N],'little'),PREFIX)
    stream,high,extra=pre[133:136]
    top,low,last=pre[-3:]
    mid=last+(extra<<LAST)+(d[14]<<(LAST+MID))
    nodes=tuple(pre[i]+(((mid>>i)&1)<<120)+(d[16+i]<<121) for i in range(133))
    rem=tuple(pre[136+i]+(d[10+i]<<104) for i in range(4))
    return Sig(low+(high<<88),d[4:9],top+(d[9]<<80),rem,nodes,d[149:],stream)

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
    assert prod(PREFIX)==1<<(8*N)
    assert prod(PREFIX)*SMALL*422*509*(1<<4114)==prod(old.PREFIX)*old.SMALL*FTS_NONCE*TOP*(1<<STREAM)
    print('prefix bytes',N,'tail bytes',SIZE-N,'unused bits',8*(SIZE-N)-log2(SMALL))
    rng=Random(2754)
    for a,b in product(range(2),repeat=2):
        ws=widths(a,b)
        assert ws[4+a+b:]==old.widths(a,b)[4+a+b:]
        for i in range(250):
            n=(0,SMALL-1)[i] if i<2 else rng.randrange(SMALL)
            pre=(bytes(N),b'\xff'*N)[i] if i<2 else rng.randbytes(N)
            raw=pre+n.to_bytes(SIZE-N,'little')
            p=decode(raw)
            assert encode(p)==raw
            assert p.nodes[0]<GUARD and max(p.nodes[1:])<CHAIN
            assert p.nonces[4]<FTS_NONCE
            if p.top<509<<80 and FTS_NONCE<=422 and STREAM<=4114:
                assert old.decode(old.encode(p))==p
            rs=tuple(1<<w for w in ws)
            assert join(split(p.stream,rs),rs)==p.stream
        print(a,b,'slots',len(ws),'stream bits',sum(ws))
    for raw in (bytes(N)+SMALL.to_bytes(SIZE-N,'little'),b'\xff'*SIZE,bytes(SIZE-1),bytes(SIZE+1)):
        try:decode(raw)
        except ValueError:continue
        raise AssertionError()
    p=decode(bytes(SIZE))
    for v in (replace(p,stream=1<<STREAM),replace(p,nonces=(0,0,0,0,FTS_NONCE))):
        try:encode(v)
        except ValueError:continue
        raise AssertionError()
    topmax=MERKLE//(5<<19)
    good=bad=0
    for u,x,rem in product((0,topmax-1,topmax,topmax+1),(0,2**19-1,MERKLE-1),range(5)):
        high,z=divmod(u,T)
        v=replace(p,top=high)
        pk=((x>>19)+rem)%5
        y=((5*u+rem)<<19)+x%2**19
        try:
            t,_=carriers(decode(encode(v)),z,(0,)*4,pk,x)
        except ValueError:
            assert y>=MERKLE
            bad+=1
        else:
            assert t==y<MERKLE
            good+=1
    assert (good,bad)==(36,24)
    for i,k in enumerate(CT):
        for n in (0,1,LEAF-1,LEAF,LEAF+1):
            a,c=divmod(n,k)
            v=[0]*4
            v[i]=a
            w=[0]*4
            w[i]=c
            try:
                _,leaves=carriers(decode(encode(replace(p,rem=tuple(v)))),0,w,0,0)
            except ValueError:
                assert n>=LEAF
            else:
                assert leaves[i]==n<LEAF
    print('60 top contexts and 20 leaf boundaries checked')
    print('1000 canonical byte strings, four malformed inputs and two out-of-range fields checked')
if __name__=='__main__':test()
