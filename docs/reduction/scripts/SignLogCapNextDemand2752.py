"""Independent next-output and prefix-demand checks on small trees."""
from itertools import product
from bisect import bisect_left
lists = [p for n in range(6) for p in product(range(2), repeat=n)]
same = advance = gap = 0
for xs, ys in product(lists, repeat=2):
    stop = min(2*len(xs), 2*len(ys)+1)
    blocks = []
    prefix = [0]
    for s in range(stop):
        j = s//2
        if s%2:
            block = [(i,j) for i in range(j+1) if xs[i]==ys[j]]
        else:
            block = [(j,i) for i in range(j) if xs[j]==ys[i]]
        blocks.append(block)
        prefix.append(prefix[-1]+len(block))
    # Compare to sorting the Cartesian product by time of second arrival.
    all_pairs = [(i,j) for i,x in enumerate(xs) for j,y in enumerate(ys)
                 if x==y and max(2*i,2*j+1)<stop]
    all_pairs.sort(key=lambda p:max(2*p[0],2*p[1]+1))
    assert len(all_pairs) == prefix[-1]
    total = 0
    for m, expected in enumerate(all_pairs):
        t,u = (bisect_left(prefix,n) for n in (m,m+1))
        assert t <= u and u > 0
        if m < prefix[t]:
            same += 1
            assert t == u and prefix[t-1] < m
        else:
            advance += 1
            gap = max(gap,u-t)
            assert t < u and all(not blocks[v] for v in range(t,u-1))
        assert blocks[u-1][m-prefix[u-1]] == expected
        total += (u+1)//2 - (t+1)//2 + u//2 - t//2
        assert total == u
assert same and advance and gap > 1
print(same, "same-block requests,", advance, "advancing requests, maximum gap", gap)
