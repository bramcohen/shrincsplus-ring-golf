"""Dense age-cap counts at each mode over 23 loads."""
from math import comb


def tags(n,t):
    return 1 if n==0 or n>=t else (3 if n==1 else 4)


def count(q,a,b,t):
    return sum((q+1-x-y-z)*tags(x,t)*tags(y,t)*tags(z,t)
               for x in range(q+1)
               for y in range(min(a,q-x)+1)
               for z in range(min(b,q-x-y)+1))


for a,b,t in [(29,29,3),(3,3,3),(4,3,3),(4,4,3),(5,4,3),(5,5,3),(5,5,5)]:
    sizes=[count(q,a,b,t) for q in range(6,29)]
    assert all(v<=comb(q+2,2)*4*(a+3*t-3)*(b+3*t-3)
               for q,v in enumerate(sizes,6))
    print(a,b,t,sum(sizes),sizes[-1])
