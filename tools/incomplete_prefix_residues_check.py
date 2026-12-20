"""Test the residue quotient injection and the partial final wrap."""
from collections import defaultdict

count = 0
for start in (0, 1, 37, 1024, 2048):
    for n in range(16):
        groups = defaultdict(set)
        for word in range(1 << n):
            target = ((start << n)+word) % 2049
            quotient, offset = divmod(word, 2049)
            assert offset == (target-(start << n)) % 2049
            assert quotient not in groups[target]
            groups[target].add(quotient)
            full, rest = divmod(1 << n, 2049)
            assert quotient < full+(offset < rest)
            count += 1
print(count, "residue quotients checked")
