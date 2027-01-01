"""Compute exact winners of each level across the 20 retained sieve rates."""
from functools import cache
from hashlib import sha256
from math import prod
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlySieve as S

RATES = (30,31,32,33,34,35,36,37,38,40,41,43,45,46,50,52,53,63,65,66)


@cache
def vector(i, m, g, c):
    out = []
    for r in RATES:
        base = [prod(range(r-m+1, r+1)) for m in range(6)]
        v = S.small(29, r, m, c, g, base)
        levels = S.levels(i, v) if v else ()
        out.extend(levels)
        out.extend([0]*(8-i-len(levels)))
    return tuple(out)


def replay():
    rows = S.menus(29)
    parts, reduced, images, winners = set(), set(), set(), set()
    comparisons = kept = pieces = 0
    h = sha256()
    for (i, menu), cols in sorted(rows):
        entries = [vector(i, *t) for t in menu]
        target = tuple(map(max, zip(*entries)))
        images.add((i, target))
        parts.update((i, *t) for t in menu)
        remaining = {j for j, x in enumerate(target) if x}
        used = []
        while remaining:
            k = max(range(len(menu)), key=lambda k: sum(entries[k][j] == target[j] for j in remaining))
            used.append(menu[k])
            remaining = {j for j in remaining if entries[k][j] != target[j]}
        assert all(x == max((vector(i, *t)[j] for t in used), default=0) for j, x in enumerate(target))
        reduced.add((i, tuple(sorted(used))))
        winners.update((i, *t) for t in used)
        comparisons += len(menu)
        kept += len(used)
        pieces += len(cols)
        h.update((repr((i, menu, sorted(cols.items()), used))+'\n').encode())
    print('menus', len(rows), 'column weights', pieces, 'reduced', len(reduced), 'images', len(images))
    print('terms', comparisons, kept, 'distinct', len(parts), len(winners))
    print('digest', h.hexdigest())


if __name__ == '__main__':
    replay()
