"""Conditional heavy comparisons at b2173cee2. Run with python3 -I -B."""
from fractions import Fraction
from itertools import product

# Coordinates are ticks, source bytes and two-pass seconds, all lower is better.
# Full split and ledger both already pay for the same selection proof.
split = dict(old=(390492639 + 9286386 + 21242, 0, 0),
             ledger=(390492639 + 9286386, 0, 60),
             tight=(388974387 + 9256927 + 21242, 0, 60))
endpoint = {0: (0, 0, 0), 20: (3, -268230, -1170), 13: (36688, -265119, -1170)}
sweep = {n: (t, 4096 if n < 624 else 0, -s) for n, t, s in [
    (624, 5284316, 0), (565, 5284316, 123), (435, 5285354, 394),
    (345, 5294647, 582), (287, 5335126, 703), (265, 5386398, 748),
    (221, 5801368, 840), (194, 7157859, 896)]}
cut = {0: (236771465, 0, 0), 4: (236771465 + 742482, 0, -48),
       5: (236771465 + 1320238, 0, -67)}
menus = split, endpoint, sweep, cut
bases = dict(A=('old', 0, 624, 0), B=('ledger', 0, 624, 0),
             C=('tight', 20, 287, 0), D=('tight', 20, 287, 4),
             E=('tight', 0, 287, 0))


def cost(row):
    return tuple(map(sum, zip(*(m[k] for m, k in zip(menus, row)))))


def bill(row):
    return Fraction(109 * 4002, 4379) + Fraction(cost(row)[0], 2**20)


def improves(x, y):
    return x != y and all(a <= b for a, b in zip(x, y))


def pairs(base):
    for row in product(*menus):
        changes = [(m[j][0] - m[i][0], i, j)
                   for m, i, j in zip(menus, base, row) if i != j]
        if len(changes) != 2:
            continue
        buy, spend = sorted(changes, key=lambda x: x[0])
        if buy[0] < 0 < spend[0] and improves(cost(row), cost(base)):
            yield row, buy, spend


if __name__ == '__main__':
    for name, base in bases.items():
        assert bill(base) <= Fraction(71358, 100)
        choices = list(pairs(base))
        print(name, base, len(choices), 'pairs')
        for row, buy, spend in choices:
            if any(improves(cost(other), cost(row)) for other, *_ in choices):
                continue
            delta = tuple(a - b for a, b in zip(cost(row), cost(base)))
            print(' buy', buy, 'spend', spend, 'net', delta, 'bill', float(bill(row)))
