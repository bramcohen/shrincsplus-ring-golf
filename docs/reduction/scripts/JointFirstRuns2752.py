"""First live arrivals on actual eight-turn prefixes, before any other site prescriptions."""
import sys
from collections import Counter
from fractions import Fraction

from math import ceil, perm
from pathlib import Path

sys.path.insert(0, str(Path("docs/reduction/scripts").resolve()))
import Uniform2754WorkerThreeEarlyWords as words
import Uniform2754WorkerThreeEarlyRates as rates

def states(u):
    # Target prefix X includes its owner followed by its first eight turns.
    classes = Counter()
    for x in range(u * 256):
        hits = []
        for s in range(8):
            y = x >> (7-s)
            width = u << (s+1)
            # Opposite low bit is equivalent to an odd, nonzero sheet difference.
            count = sum(0 <= y+2049*k < width for k in range(-7,8,2))
            assert width <= 16384
            hits.append(count << (7-s))
        assert not any(hits[:4])
        classes[tuple(hits[4:])] += 1
    return classes

def day_counts(n,m):
    if n==1:
        yield (m,)
        return
    for i in range(m+1):
        for row in day_counts(n-1,m-i):
            yield (i,)+row

def arrival(u,q,classes):
    total=(u-1)*256
    prices=tuple(ceil(32*rates.basic(u,q,s)) for s in range(4,8))
    tested=tight=erased=0
    best=Fraction(0)
    point=None
    for counts in classes:
        none=total-sum(counts)
        assert none>=0
        live=[i for i,w in enumerate(counts) if w]
        if not live:
            continue
        for m in range(1,min(q,14)+1):
            for ds in day_counts(len(live),m):
                product_hits=1
                weighted=0
                for i,d in zip(live,ds):
                    product_hits*=counts[i]**d
                    weighted+=prices[i]*d
                # Maximize over c for fixed number of initial owners by setting c=a.
                for a in range(q-m+1):
                    upper=weighted-32*a*m
                    for l in range(1,m):
                        upper*=max(0,max(prices)-32*(a+l))
                    left=m*perm(q-a,m)*product_hits*none**(q-a-m)*(2*2048*32)**m
                    right=upper*total**(q-a)
                    assert 0<left<=right,(u,q,counts,m,ds,a,left,right)
                    relaxed=left*total**(q-a-m)
                    cap=right*none**(q-a-m)
                    assert relaxed<=cap
                    erased+=relaxed==cap
                    if relaxed==cap:
                        print("relaxed equality",u,q,counts,ds,m,a)
                    tested+=1
                    tight+=left==right
                    if left*best.denominator>right*best.numerator:
                        best=Fraction(left,right)
                        point=(counts,ds,m,a)
    return tested,tight,best,point,erased

def ranks():
    # Rebuild each joint rank/turn loss event directly from first divergence.
    book=1
    alphabet=words.words(book)
    checked=0
    counters=[Counter() for _ in range(16)]
    for target,wt in alphabet.items():
        cmp=Counter()
        for helper,n in alphabet.items():
            cmp[sum(1<<i for i in range(4) if helper[i]<target[i])]+=n
        profile=[[[] for _ in range(5)] for _ in range(16)]
        for r in range(5):
            out=Counter()
            for turns in range(16):
                end=next((i for i in range(r,4) if turns>>i&1),4)
                run=(1<<end)-(1<<r)
                for mask,n in cmp.items():
                    lost=(mask & run) | ((1<<r)-1) | (15 & (-1 << (end+1)))
                    out[lost,end==4]+=n
            for s in range(16):
                profile[s][r]=tuple(sum(n for (lost,h),n in out.items()
                                         if h==side and s & lost == s) for side in [False,True])
                checked+=1
        for s,p in enumerate(profile):
            counters[s][tuple(p)]+=wt
    assert counters==words.profiles(book)
    print('rank word pairs',sum(alphabet.values())**2,'profile coordinates',checked)

ranks()
for u in [16,32,64]:
    classes=states(u)
    result=[arrival(u,q,classes) for q in range(4,29)]
    worst=max(range(25),key=lambda i:result[i][2])
    print(u,'classes',len(classes),'tests',sum(x[0] for x in result),
          'equal',sum(x[1] for x in result),'relaxed_equal',sum(x[4] for x in result),'peak',result[worst][2],
          'q',worst+4,'witness',result[worst][3])
