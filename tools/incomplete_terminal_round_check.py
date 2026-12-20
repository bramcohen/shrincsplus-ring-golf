"""Test all terminal first-use price chords with a grid change at one."""
from fractions import Fraction as F
from functools import lru_cache


@lru_cache(maxsize=None)
def up(n, x):
    s = 2**192 if n != 8 else (2**128-59 if x <= 1 else 2**64)
    a,b = 0,512*s
    rhs = x.numerator*s**n
    while a+1<b:
        mid=(a+b)//2
        if mid**n*x.denominator < rhs:
            a=mid
        else:
            b=mid
    assert a**n*x.denominator < rhs <= b**n*x.denominator
    return F(b,s)


def node(a,e,i):
    u = 2**max(0,a-i)
    return up(8,F(u**8,2**(e*max(i-a,0)+(8-e)*min(2,max(a-i,0)))))


def marked(a,r,i):
    return 2**max(0,a-i)*up(r,F(1,2**(min(2,max(a-i,0))+max(i-a,0)*(r-1))))


def test():
    failures=[]
    for a in range(9):
        for r in range(2,29):
            l,b = (4,6) if r<4 else (6,7) if r<8 else (7,8)
            m,w = r*(b-l),8*(r-1)-r*l
            for i in range(10):
                if marked(a,r,i)**m > node(a,l,i)**(m-w)*node(a,b,i)**w:
                    failures.append((a,r,i))
                if i:
                    assert marked(a,r,i)<=marked(a,r,i-1)
    print(len(failures),"failures out of 2430",failures[:12])
    assert not failures


if __name__ == "__main__":
    test()
