"""Check final spot lists are unchanged by any permutation of helper names."""
from itertools import permutations, product


def outline(keys, route):
    names = list(dict.fromkeys(keys))
    return list(zip(route, (names.index(k) for k in keys)))


def final_spots(tags):
    ranks = set(a for _,a in tags)
    return [max(z for z,a in tags if a == r) for r in range(len(ranks))]


count = 0
for n in range(7):
    for keys in product(range(3), repeat=n):
        route = [(i%4, (i%4+k)%2) for i,k in enumerate(keys)]
        expected = [max(z for z,k in zip(route, keys) if k == i) for i in dict.fromkeys(keys)]
        for perm in permutations(range(3)):
            assert final_spots(outline([perm[k] for k in keys], route)) == expected
            count += 1
print(count, "renaming comparisons checked")
