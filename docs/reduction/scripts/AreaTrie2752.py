"""Count all exact unit-history coincidences before a scalar area read."""
from pathlib import Path
import sys
from functools import cache
sys.path.insert(0,str(Path(__file__).resolve().parent))
import D1Schedule2752 as s
from AreaSweepSuffix2752 import counts
sg=s.sg

@cache
def weight(L):
    return [20+3*(x[1]+y[1]) for x,y in zip(counts(L-1),counts(L))]

@cache
def report(L,D,den):
    h,b,p=s.schedule(L)
    n=2049-L
    I,E=sg.nodeTables(b,p,s.F(1,den),h,16384)
    P=dict(I=I,E=E,L=L+D-1,h=h)
    units={}
    m=(n+D-1)//D
    state=[0]*m
    saved=weight(L)[0]*(m-1)
    tests=0
    for e in range(1,n):
        j=sg.decode(e)[0]
        seen={}
        for i in range(e//D,m):
            d=(i*D-e)%2049
            if (j,d) not in units:
                units[j,d]=sg.units(P,0,j,d)
            key=state[i],units[j,d]
            state[i]=seen.setdefault(key,len(seen))
        saved+=weight(L)[e]*(m-e//D-len(seen))
        tests+=m-e//D
        if len(seen)==m-e//D:
            break
    return e,saved,tests

def main():
    for mixed in (True,False):
        z=[report(L,s.block(L) if mixed else 16,d)
           for L in range(7 if mixed else 9,37) for d in (5,1000000)]
        e,a,t=zip(*z)
        print(mixed,max(e),2*sum(a),sum(t),2*sum(a)-20*sum(t))

if __name__=='__main__':
    main()
