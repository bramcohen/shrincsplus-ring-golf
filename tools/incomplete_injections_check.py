"""Check release intervals and the one-label correction before summing injections."""
from itertools import permutations
from math import factorial, prod


def windows():
    checks = hits = 0
    exceptions = set()
    for t in range(1, 45):
        word, slot = divmod(t-1, 4)
        for age in range(min(11, t)):
            r = t-age
            base = 1 if r <= 4*word-12 or (r <= 4*word-8 and slot >= 2) else 2
            for j in range(min(11-age, 46-t)):
                reach = 1 << (age+j)
                for d in range(-4, 5):
                    checks += 1
                    # Test intersection with the alternate band, allowing either wrap.
                    tails = range(1, 1 << age, 2) if age else [0]
                    if not any(-(1 << j) <= 1024 + ((u-1) << j) - d*reach + wrap*2049 < reach
                               for u in tails for wrap in range(-3, 4)):
                        continue
                    hits += 1
                    prior = {1: 1, 2: 2}.get(abs(d), 4)
                    if base*prior*reach < 2048:
                        assert age == 0 and d == 1 and j == 9
                        assert 2*base*prior*reach >= 2048
                        exceptions.add(t)
    assert checks == 22671 and exceptions == set(range(1, 37))
    return checks, hits, len(exceptions)


def injections():
    from itertools import combinations
    count = 0
    for q in range(1, 9):
        fees = [2, 1, 4, 2, 8, 1, 2, 4][:q]
        for d in range(q+2):
            cost = factorial(d)*sum(prod(c) for c in combinations(fees, d))
            total = 0
            for slots in permutations(range(q), d):
                total += prod(fees[a]*(2 if a == 0 else 1) for a in slots)
                count += 1
            assert total <= 2*cost
            if d > q:
                assert cost == 0
    return count


if __name__ == "__main__":
    print(windows(), injections())
