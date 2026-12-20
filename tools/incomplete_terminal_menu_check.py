"""The 23 possible paid runs and their activation lags."""
from fractions import Fraction as Q
for paid in (False,True):
    for base in (0,4):
        runs = {}
        if paid:
            for d in range(5):
                runs["center",d] = (0,min(d+1,4))
        for j in range(4):
            for name in ("visit","send"):
                runs[name,j]=(base+j,1)
            for d in range(j+1,5):
                runs["join",j,d]=(base+j,1+min(4,d+1)-(j+1))
        assert len(runs)==18+5*paid
        for prices in (list(range(1,10)),[1]*9):
            assert sum(Q(prices[i],2**k) for i,k in runs.values()) == (
                paid*prices[0]+Q(3,2)*sum(prices[base:base+4]))
print("paid and fresh-only menus at both offsets")
