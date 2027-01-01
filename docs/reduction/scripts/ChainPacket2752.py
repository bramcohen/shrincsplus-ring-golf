"""Compare original released-slot tariffs and an exact countdown on 44 dates."""
from collections import Counter
from itertools import product


def charge(left, peak):
    if not left:
        return 1
    if left == 1:
        return 2
    if left == 2:
        return min(4, peak)
    return peak


def check():
    groups = Counter()
    keys, joint, suffixes = set(), set(), set()
    for j in range(44):
        b, c = divmod(j, 4)
        for r in range(1, j+2):
            a, i = divmod(r-1, 4)
            left = max(0, 4*a+14-j)
            assert left <= 14
            assert max(0, left-1) == max(0, 4*a+14-(j+1))
            base = 1 if r <= 4*b-12 or (r <= 4*b-8 and c >= 2) else 2
            outer = 8 if r > 4*b-8 else 4 if r > 4*b-12 and c == 0 else base
            for rad, mark in product((1, 2, 4), (False, True)):
                if rad == 4 and i == 0 and not mark:
                    continue
                premium = rad if mark else 1
                if premium == 2:
                    continue
                credit = 1 if mark else rad
                high = premium == 4
                tier = (8 if b-a <= 2 and high else
                        4 if b-a == 3 and not c and high else
                        2 if b-a <= 2 or (b-a == 3 and c < 2) else 1)
                for d in range(-rad, rad+1):
                    if not d:
                        continue
                    prior = 1 if abs(d) == 1 else 2 if abs(d) == 2 else 4
                    tag = base * prior
                    if abs(d) >= 2:
                        tag = min(tag, outer)
                    p, t = 2*prior, 8 if high else 2
                    assert (tag, tier) == (charge(left, p), charge(left, t))
                    assert tag <= credit*tier
                    keys.add((j, left, p, t))
                    joint.add((left, p, t))
                    suffixes.add(tuple((charge(l, p), charge(l, t))
                                       for l in range(left, -1, -1)) if left else ((1, 1),))
                    groups[tag, tier] += 1
    print('observations', sum(groups.values()), 'dated keys', len(keys))
    print('shared keys', len(joint), 'distinct suffixes', len(suffixes))
    for pair, count in sorted(groups.items()):
        print(*pair, count)


if __name__ == '__main__':
    check()
