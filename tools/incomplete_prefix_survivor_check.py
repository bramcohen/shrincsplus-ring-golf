"""Compare latest helper spots with the surviving marks after deleting sources."""
from itertools import combinations, permutations

count = 0
for n in range(1, 7):
    for k in range(min(2,n)+1):
        for chosen in combinations(range(n), k):
            for later in permutations(chosen):
                for split in range(n+1):
                    route = [(a, (a,a)) for a in range(n)]
                    route[split:split] = [(a, (10,100+a)) for a in later]
                    final = [max(z for i,z in route if i == a) for a in dict.fromkeys(i for i,z in route)]
                    sources = {(a,a) for a in chosen}
                    kept = [z for _,z in route if z not in sources]
                    assert len(final) == len(set(final)) and sorted(final) == sorted(kept)
                    count += 1
print(count, "survivor list comparisons checked")
