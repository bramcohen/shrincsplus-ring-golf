"""Check broad Walk mode formulas, including reset after taking raw sums."""
from itertools import product

assert __debug__
ordinary=fresh=0
for q in range(6,29):
    for c in range(6,q+1):
        for x in range(q-c+1):
            for r in range(q-c-x+1):
                ordinary+=(1+3*(x>0))*(1+3*(r>0))
                fresh+=(1+(x>0))*(1+(r>0))
assert ordinary==186484 and fresh==50876
pair=3*(15*ordinary+7*fresh)
scalar=18*fresh
print(ordinary,fresh,pair,scalar)
for rate in (30,45,60):
    print(rate,2*(rate*pair+10*scalar),1208416320-2*(rate*pair+10*scalar))

def pack(xs,r):
    return sum(n*r**i for i,n in enumerate(xs))
def unpack(n,r,count):
    return [n//r**i%r for i in range(count)]
for seed in range(53):
    for c in range(6,29):
        # At each split h=1 admits all four incoming-zero contributions.
        # The incoming-one rows already have only nonempty tags.
        table=[[[((seed+1)*7+d*3+t*5+s*13+d*t*11)%37 for t in range(6)]
                for s in range(c+1)] for d in range(c-5)]
        E=[]; N=[]; J=[]
        for s in range(c):
            a=[max(row[s][t] for row in table) for t in range(6)]
            E+=a[:2]; N+=a[2:4]; J+=a[4:]
        E+=[max(sum(row[c][:4]) for row in table),0]
        N+=[0,0]
        J+=[max(sum(row[c][4:]) for row in table),0]
        extra=max(sum(row[c][2:4]) for row in table)
        r=1+64*max(E+N+J+[extra])
        for a,b,f in product([0,1,7],repeat=3):
            one=unpack((a+f)*pack(E,r),r,len(E))
            zero=unpack(a*pack(E,r),r,len(E))
            zero[-2]+=f*extra
            same=unpack((a+f)*pack(N,r)+b*pack(J,r),r,len(E))
            for h,em in enumerate([zero,one]):
                assert em[-2]+same[-2]==a*E[-2]+f*(E[-2] if h else extra)+b*J[-2]
                assert all(em[t]==(a+h*f)*E[t] and same[t]==(a+f)*N[t]+b*J[t]
                           for t in range(2*c))
print('checks',53*23*27)
