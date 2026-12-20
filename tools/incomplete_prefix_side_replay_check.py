"""Compare a backward weighted recurrence with explicit primary side trails."""
from fractions import Fraction as F
from math import prod

count = 0
for end in range(6):
    for gap in range(3):
        for reverse in (True, False):
            spans = [(0,1),(1,3),(3,4),(1,2),(2,5)]
            arcs = [(end-r,end-l) if reverse else (l,r) for l,r in spans]
            def moves(prev, pos):
                return [i for i,(a,b) in enumerate(arcs) if prev < a <= pos+gap and pos < b <= end]
            def trails(n, prev, pos):
                ans = {()} if pos == end else set()
                if n:
                    for i in moves(prev,pos):
                        ans.update((i,)+xs for xs in trails(n-1,pos+gap,arcs[i][1]))
                return ans
            def weight(i):
                return F(1+i, 16)
            def replay(n, prev, pos):
                total = F(pos == end)
                if n:
                    total += sum(weight(i)*replay(n-1,pos+gap,arcs[i][1]) for i in moves(prev,pos))
                return total
            for n in range(7):
                total = sum(prod(map(weight,xs)) for xs in trails(n,-1,0))
                assert total == replay(n,-1,0)
                count += 1
print(count, "weighted side recurrence comparisons checked")
