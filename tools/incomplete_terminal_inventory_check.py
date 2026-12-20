"""A future-only predicate survives changes to each earlier rank word."""
from itertools import product

for cut in (28,32,36,40,44):
    offset = cut//4
    for ranks in product((0,1),repeat=12):
        early = tuple(1-x for x in ranks[:offset])+ranks[offset:]
        def choose(v):
            probes = v[offset:] if cut not in (36,40) else v[offset::2]+v[-1:]
            return tuple(i for i,x in enumerate(probes) if x)
        assert choose(ranks) == choose(early)
print("20480 rank-prefix replacements")
