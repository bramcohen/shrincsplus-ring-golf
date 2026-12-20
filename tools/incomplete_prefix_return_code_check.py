"""Recover the name order, degree and bit price from matched return positions."""
from itertools import permutations, combinations

count = 0
for n in range(1, 7):
    heads = list(range(n))
    for r in range(min(3,n)+1):
        for chosen in combinations(heads, r):
            for latest in permutations(chosen):
                for shift in range(n+1):
                    route = [("head",i) for i in heads]
                    route[shift:shift] = [("later",i) for i in latest]
                    def source(z):
                        return ("head", z[1])
                    labels = [source(z) for z in route]
                    names = list(dict.fromkeys(labels))
                    keys = [n-1-z[1] for z in route]
                    assert [names.index(k) for k in labels] == [list(dict.fromkeys(keys)).index(k) for k in keys]
                    assert len(set(route)-{("later",i) for i in latest}) == len(names)
                    assert sum(10-source(z)[1] for z in route if z[0] == "later") == sum(10-i for i in chosen)
                    count += 1
print(count, "return code comparisons checked")
