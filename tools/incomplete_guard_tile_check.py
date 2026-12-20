"""Check both incoming directions at each late guard contact."""
from itertools import product

seen = set()
for lag, offsets in enumerate(((0,1024,1025),(1024,1025,1026))):
    for off, bits, branch in product(offsets, product(range(2),repeat=2-lag),range(1+lag)):
        raw = off+2049*branch
        y = (raw//2,raw%2,bits[0]) if lag else (off,*bits)
        site, u, v = y
        assert site in (0,512,513,1024,1025,1536,1537)
        assert ((2*site+u)%2049,v)==((off if lag else (2*off+bits[0])%2049),bits[-1])
        assert y not in seen
        seen.add(y)
print(len(seen),"distinct guard tiles")

def step(x,b):
    return (2*x+b)%2049

def tests(m,opp,v,a,b,c,d,j,k):
    t = step(0,j)
    side = opp is not None and (m == 1-j or opp==1-j and a)
    return (step(m,v)==step(t,1-k) or step(m,1-v)==step(t,1-k) and b,
            step(m,v)==step(t,k) and c or step(m,1-v)==step(t,k) and d,
            *(side or step(1-j,w) in (step(m,0),step(m,1)) for w in (0,1)))

for x,u,v in seen:
    for args in product((0,1),repeat=6):
        m, opp = step(x,u), step(x,1-u)
        late = x not in (0,1024,1025)
        source = tests(m,None if late else opp,v,*args)
        dest = tests(m,opp,v,*args)
        assert all(not h or t for h,t in zip(source,dest))
print("1536 guard mask comparisons")
