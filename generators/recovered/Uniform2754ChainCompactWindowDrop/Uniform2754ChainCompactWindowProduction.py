"""Sparse production roots and reachable nodes for ChainWitness.planOfCheck.

Use P,N,roots,charges=production(20,7,7). P and N follow the WitnessPilot
convention. Each root key and node key is (number of labels, cut, threshold).
Both scales are 2^52. Charges are integers in units of 1/65536.
Only the nonterminal and t=33 split profiles use this family.
"""
from functools import cache
from Uniform2754ChainCompactWindowExact import SCALE as S,prod,up,solve,window
from Uniform2754ChainCompactWindowEarlier import previous
from Uniform2754ChainCompactWindowTariff import active
from Uniform2754ChainCompactWindowCore import cap

def production(q=20,d=7,f=7,u=0,v=0,t=0,marked=0):
    assert 4<=q<=28 and 1<=f<=d<=9 and min(u,v)>=0 and u+v<=q
    assert (t==0 and marked==0) or (t==33 and marked in (0,1,2,8))
    R,H,T=[previous(q,d,h)for h in (11,10,9)]
    def fee(c,x):return up(x*active((f,),d,c),100)
    @cache
    def profile(c):return tuple(fee(c,x)for x in cap(R(c),H(c),v+marked))
    P=[[sum(profile(c)[:n]) for c in range(9)] for n in range(q+1)]
    proof={}
    zero=t==0 and not u+v
    ends={(2,w):0 for w in (512,768,0)}if zero else {(512>>c,w):0 for c in range(6)for w in (512,768)}
    solve(q,cut=2,t=t,profile=profile,proof=proof,ends=ends)
    N={};roots=set()
    def F(n,m,c):
        m=max(0,m)
        key=n,c,m
        if key in N:return N[key][0]
        value,b=proof[n,m,c]if m else (S,-1)
        if b==-1:assert value>=S
        elif b==-2:assert (1024>>c)*n<m
        elif b==0:
            assert value*S>=S*F(n,m,c+1)+P[n][c]*F(n-1,m-(1024>>c),c)
        else:
            assert 2<=b and b*n<m
            # Include every child, even a zero-weight term, for table checkers.
            bound=sum(max(0,min(m,1024>>j)-b)*P[n][j]*F(n-1,m-(1024>>j),c)for j in range(c,9))
            assert value*S*(m-b*n)>=bound
        N[key]=(value,1 if b==-1 else 2 if b==-2 else 3 if b==0 else b+4)
        return value
    @cache
    def G(n,lo,hi,c):
        if lo>=hi:return S
        m=hi-lo-window(q,35-t,hi-lo)
        if m<=0:return S
        if not n:return 0
        if c>=2:
            roots.add((n,c,m))
            return F(n,m,c)
        best=0
        for x in range(1<<c):
            a=max(0,(2*x-1)*(512>>c));b=(2*x+1)*(512>>c)
            if a>=hi or b<=lo:continue
            assert a<=lo or b>=hi
            best=max(best,prod(G(n-1,lo,a,c),G(n-1,b,hi,c)))
        return min(S,G(n,lo,hi,c+1)+prod(P[n][c],best))
    if zero:
        A,B=G(q,2,512,0),G(q,2,768,0)
        paid=prod(P[q][0],G(q-1,2,512,0))
        assert (A,B,paid)==(ends[2,512],ends[2,768],ends[2,0])
    else:
        pivot=sorted((x-y for x,y in zip(T(0),R(0))),reverse=True)
        ordinary=min(P[q][0]+sum(pivot[:u]),sum(T(0)))
        pool=[sum(fee(c,x)for x in T(c)[:u])for c in range(5)]
        def price(w):
            for c in range(6):assert G(q,512>>c,w,1)==ends[512>>c,w]
            return min(S,G(q,16,w,1)+prod(ordinary,G(q,512,w,1))+
                       sum(prod(pool[c],G(q,512>>c,w,1))for c in range(1,5)))
        A,B=price(512),price(768)
        paid=prod(P[q][0],A)
    return P,N,sorted(roots),(up((B+paid)*65536,S),up(A*65536,S))
if __name__=='__main__':
    import sys
    P,N,roots,charges=production(*map(int,sys.argv[1:]))
    print('SP=SF=',S,'nodes',len(N),'charges / 65536',charges)
    print('P[-1]',P[-1])
    for r in roots:print(r,N[r][0])
