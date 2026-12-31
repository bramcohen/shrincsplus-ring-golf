"""Post-admission aggregation by the destination ages of ordinary Walk steps."""
from math import comb


def tags(n,t):
    return 1 if n==0 or n>=t else (3 if n==1 else 4)


def count(a,b,t,h):
    pairs=near=far=front=wide=merged=channels=0
    for q in range(6,29):
        for c in range(q+1):
            slots=comb(min(h-1,c)+2,2)
            for x in range(min(q-c,a)+1):
                for z in range(min(q-c-x,b)+1):
                    n=tags(x,t)*tags(z,t)
                    g=(1+int(0<x<t))*(1+int(0<z<t))
                    pairs+=n
                    near+=n*slots
                    far+=n*(c>=h)
                    front+=g*slots
                    wide+=g*(c>=h)
                    merged+=n*(c+1)
                    channels+=n*sum(tags(j,t) for j in range(c+1))
    print(a,b,t,h,pairs,near,far,front,wide,merged,channels)


for a,b,t in [(5,5,3),(4,4,3),(5,5,5),(3,3,3)]:
    for h in (6,4,3):
        count(a,b,t,h)
