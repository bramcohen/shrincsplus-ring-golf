"""Enumerate finite trails, allowing mirrored intervals and nonzero gaps."""
from itertools import product


def trails(fuel, prev, pos):
    result = {()} if pos == end else set()
    if fuel:
        for t,(left, right) in enumerate(arcs):
            if prev < left <= pos+gap and pos < right <= end:
                result.update((t,)+xs for xs in trails(fuel-1,pos+gap,right))
    return result


count = 0
for end in range(1, 6):
    for reverse in (True, False):
        spans = [(0,1),(1,3),(3,4),(1,2),(2,5)]
        arcs = [(end-r,end-l) if reverse else (l,r) for l,r in spans]
        for gap in range(3):
            for fuel in range(4):
                accepted = set()
                for length in range(fuel+1):
                    for xs in product(range(len(arcs)), repeat=length):
                        prev, pos = -1, 0
                        for t in xs:
                            l, r = arcs[t]
                            if not (prev < l <= pos+gap and pos < r <= end):
                                break
                            prev, pos = pos+gap, r
                        else:
                            if pos == end:
                                accepted.add(xs)
                assert accepted == trails(fuel,-1,0)
                count += 1
print(count, "finite trail enumerations checked")
