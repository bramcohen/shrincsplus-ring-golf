"""Enumerate every ordinary activation bit, departure time and comparison mask."""
from collections import Counter
from fractions import Fraction
from itertools import product


def event(x,b,y,c):
    if x == y:
        return 'follow' if b == c else 'depart'
    if (2*x+b-2*y-c)%2049 == 0:
        return 'enter'
    if (2*x+b-2*y-(1-c))%2049 == 0:
        return 'visit'
    if (2*x+1-b-2*y-(1-c))%2049 == 0:
        return 'send'
    return 'silent'


def centered(start,m):
    counts = Counter()
    for d in range(start,5):
        mask = sum(1<<j for j in range(4) if j < start or j > d or (j < d and (m>>j)&1))
        counts[mask,d==4] += Fraction(1,1 << (min(4,d+1)-start))
    return counts


def check():
    for y in range(2049):
        for c in (0,1):
            actions = [event((y+a)%2049,b,y,c) for a,b in product((1024,1025),range(2))]
            assert sorted(actions) == ['enter','send','silent','visit']
    cases = 0
    for target in product(range(2),repeat=4):
        for start,m in product(range(4),range(16)):
            expected = Counter({(15^(1<<start),False):Fraction(1,2)})
            expected[15 if (m>>start)&1 else 15^(1<<start),False] += Fraction(1,2)
            expected.update({k:v/2 for k,v in centered(start+1,m).items()})
            actual = Counter()
            for a in (1024,1025):
                for bits in product(range(2),repeat=4-start):
                    x,y,mask = a,0,15
                    for j,b in enumerate(bits,start):
                        c = target[j]
                        e = event(x,b,y,c)
                        if j == start and e == 'silent':
                            break
                        if e in ('visit','depart') or (e in ('follow','send') and not (m>>j)&1):
                            mask ^= 1<<j
                        x,y = (2*x+b)%2049,2*y+c
                    else:
                        actual[mask,x==y] += Fraction(1,1<<(4-start))
            assert expected == actual
            cases += 1
    print(4098, "site/bit partitions,", cases, "fresh laws")


if __name__ == "__main__":
    check()
