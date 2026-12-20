"""Enumerate overlapping calendar times before pricing a reused repair."""
from fractions import Fraction


def possible(u, z, v, y):
    if u > v:
        u, z, v, y = v, y, u, z
    return (y - (z << (v - u))) % 2049 < 1 << (v - u)


def trajectories():
    checks = 0
    for word in range(16):
        for slot in range(1, 5):
            y = word >> (4 - slot)
            sibling = y ^ 1
            for j in range(9):
                n = 1 << j
                top = 3*n//4 if slot < 4 and j <= 7 else n//2
                for x in range(top + 1 + (j == 0 and slot < 4)):
                    z = (1024 + sibling*n + (x if sibling < y else n-x)) % 2049
                    u = slot + j
                    if x == n:
                        target = word >> (3 - slot)
                        silent = [(2*z+b) % 2049 for b in (0, 1)
                                  if (2*z+b) % 2049 not in (target, target ^ 1)
                                  and (2*z+1-b) % 2049 != target ^ 1]
                        assert len(silent) <= 1
                        if not silent:
                            continue
                        u, z = slot+1, silent[0]
                    assert not possible(u, z, 4, word)
                    for v in range(4, slot+10):
                        a = v-4
                        for b in range((1 << a)+1):
                            hit = possible(u, z, v, (word << a)+1024+b)
                            assert not hit or (v-slot == 9 and x == 0 and u < v)
                            checks += 1
    return checks


def fees():
    count = 0
    for t in range(29, 37):
        for inner in (False, True):
            if inner and t % 4 == 0:
                continue
            for j in range(2+inner, (7 if inner or t >= 35 else 8)+1):
                for guard in (False, True):
                    for h in ([44-t] if guard else range(9, 45-t)):
                        assert h > j
                        def price(width, lag):
                            return Fraction(((width << lag)+2048)//2049, 1 << lag)
                        edge = price(1 + (1 << (j-2-inner)), h-j+1)
                        mid = price((1 << (j-1-inner))-1, h-j)
                        total = edge + (0 if h == 9 and not guard else mid)
                        assert total <= Fraction(3 << (j+max(0,t-34)), 2048)
                        count += 1
    return count


if __name__ == "__main__":
    print(trajectories(), "trajectory tests,", fees(), "grouped fees")


def contractions():
    from math import comb, factorial, perm
    count = 0
    for older in range(29):
        for reuse in range(older+1):
            assert sum(comb(older, j)*comb(0, reuse-j)*factorial(reuse)
                       for j in range(reuse+1)) == perm(older, reuse)
            for ordinary in range(29-older):
                for survivors in range(ordinary+1):
                    for r in range(min(reuse, ordinary-survivors)+1):
                        slots = reuse-r
                        assert comb(ordinary-survivors, r)*perm(older, reuse) == (
                            perm(older, slots)*comb(older-slots, r)*perm(ordinary-survivors, r))
                        count += 1
    return count


if __name__ == "__main__":
    print(contractions(), "contraction counts")
