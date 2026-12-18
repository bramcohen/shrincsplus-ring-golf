"""Pessimistic pre-span envelope including three older pins for j+1..j+9.
Assumes L>=11 at every label and special first coincidence charged separately.
"""
from Uniform2754ChainCompactWindowExact import *
def previous(q,delta,lag=11):
    @cache
    def profile(c):
        s=delta+c
        regular=(9,10)+(11,)*max(0,q-5)
        old=() if s<9 else (8,) if s==9 else (min(s-1,11),)*3
        return sorted((coeff(u,c,lag)for u in regular+old),reverse=True)[:q]
    return profile
def evaluate(q,d):
    return solve(q,cut=2,profile=previous(q,d))[0][-2:]
if __name__=='__main__':
    for q in map(int,sys.argv[1:] or (8,12,16,20,24,28)):
        print(q,'naive',solve(q,cut=2)[0][-2:],'expanded',*[evaluate(q,d)for d in range(1,10)],flush=True)
