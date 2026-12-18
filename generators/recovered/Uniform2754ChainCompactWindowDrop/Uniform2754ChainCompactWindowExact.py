"""Integer upper certificates for nonright witnesses. Conditional on pooled
position prices and on vacancy capacity. No physical comparison assumed.
"""
from functools import cache
try:
    from Uniform2754OutsideTripleInteriorWave import window
except ImportError:
    from Uniform2754ChainCompactWindowCore import window
from fractions import Fraction
import sys,os

SCALE=1<<52
def up(n,d):return (n+d-1)//d
def prod(a,b):return up(a*b,SCALE)
SUBUNITS=1
def unit(a):return up(a*1024*SUBUNITS,SCALE)/SUBUNITS if SUBUNITS>1 else up(a*1024,SCALE)

@cache
def coeff(u,c,lag):
    return up(SCALE,max(1,(1<<max(0,u+lag-c-11))-1))

def solve(q,early=(9,10),lag=11,alpha=100,t=0,cut=4,proof=None,profile=None,ends=None,slack=None):
    if profile is not None and proof is None:cut=int(os.environ.get("WINDOW_CUT",cut))
    S=tuple(sorted(early+(11,)*(q-len(early))))
    @cache
    def cost(n,c):
        if profile is not None:
            vals=profile(c)
            return up(sum(vals[:n])*(alpha if c>=2 else 100),100)
        return up(sum(coeff(u,c,lag) for u in S[:n])*(alpha if c>=2 else 100),100)
    @cache
    def F(n,m,c0):
        def write(v,branch):
            if proof is not None:proof[n,m,c0]=v,branch
            return v
        if m<=2*n:return write(SCALE,-1)
        if c0>8 or m>n*(1024>>c0):return write(0,-2)
        terms=[(min(m,1024>>c),cost(n,c)*F(n-1,m-(1024>>c),c0)) for c in range(c0,9)]
        ret=(SCALE,-1)
        ret=min(ret,(F(n,m,c0+1)+up(terms[0][1],SCALE),0))
        for s in (2,4,8,16,32,64,128,256):
            if m<=s*n:break
            ret=min(ret,(up(sum((x-s)*v for x,v in terms if x>s),(m-s*n)*SCALE),s))
        return write(*ret)
    @cache
    def G(n,lo,hi,c):
        if lo>=hi:return SCALE
        m=hi-lo-window(q,35-t,hi-lo)if t<=35 else hi-lo
        if m<=0:return SCALE
        if n<=0:return 0
        bound=F(n,m,c) if c>=2 else SCALE
        if c>=cut:return bound
        best=0
        step=512>>c
        for x in range(1<<c):
            a=max(0,(2*x-1)*step)
            b=(2*x+1)*step
            if a>=hi or b<=lo:continue
            left=G(n-1,lo,a,c)
            right=G(n-1,b,hi,c)
            best=max(best,prod(left,right))
        return min(bound,G(n,lo,hi,c+1)+prod(cost(n,c),best))
    native=profile is not None and 2<=cut<=4 and alpha==100 and proof is None and slack is None and os.getenv('WINDOW_EXACT_LIB')
    if native:
        import Uniform2754ChainCompactWindowNative as N
        grant,second,residual,paid0=N.solve(q,t,profile,ends,cut)
    else:
        grant=G(q,0,512,0)
        second=G(q,0,768,0)
        residual=G(q,0,896,0)
        paid0=prod(cost(q,0),G(q-1,0,512,0))
    paid1=prod(sum(coeff(u,1,9)for u in S),second)
    base=prod(SCALE+second,residual+paid0+paid1)
    adjacent=prod(SCALE+second,grant)
    if proof is not None:
        for n,L in ((q,768),(q,512),(q-1,512),(q-1,256),(q-2,256)):
            F(n,L-window(q,35-t,L),2)
    if ends is not None and not native:
        for lo,hi in ends:
            if lo==2:
                ends[lo,hi]=G(q,lo,hi,0) if hi else prod(cost(q,0),G(q-1,2,512,0))
                continue
            ends[lo,hi]=G(q,lo,hi,1) if slack is None else F(q,hi-lo-window(q,35-t,hi-lo)-slack,1)
    F.cache_clear()
    G.cache_clear()
    return tuple(map(unit,(base,adjacent,second,second+paid0,grant))), (grant,second,residual,paid0,paid1)

if __name__=='__main__':
    for q in range(4,29):
        for alpha in (100,110):
            z,b=solve(q,alpha=alpha)
            print(q,alpha,*z,*b,flush=True)
