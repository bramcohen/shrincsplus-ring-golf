"""Minimum common cut certificates for the retained main and extra height sums."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import ast
import re
import sys


def arms(text):
    return {int(t): ast.literal_eval(s)
            for t, s in re.findall(r'^  \| (\d+) => (\[.*\])$', text, re.M)}


def replay(src):
    def get(suffix):
        return (src/f'Uniform2752RetainedFront{suffix}.lean').read_text()
    rows = arms(get('Bound').split('def rowL')[1])
    assert len(rows) == 20
    counts, wins = Counter(), Counter()
    digest = sha256()
    bits = total = 0
    for r, row in sorted(rows.items()):
        assert len(row) == 21
        extra = arms(get(f'ExtraR{r}').split('def litE')[1].split('theorem')[0])
        tab = ast.literal_eval(get(f'MainR{r}').split('def mainTab : List Nat := ', 1)[1].split('\n\ntheorem', 1)[0])
        for i, target in enumerate(row):
            main = [sum(tab[21*h+c] for c in range(i, 21, 7)) for h in range(8)]
            rest = [sum(dict(extra.get(c, ())).get(h, 0) for c in range(i, 21, 7)) for h in range(8)]
            values = [x+y for x, y in zip(main, rest)]
            assert max(values) == target
            wins[values.index(target)] += 1
            todo, cuts, pivots = set(range(8)), [], []
            while todo:
                pivot = min(todo, key=lambda h: (target-rest[h], h))
                cut = target-rest[pivot]
                keep = {h for h in todo if main[h] <= cut}
                assert pivot in keep and all(cut+rest[h] <= target for h in keep)
                assert all(target-rest[old] < main[pivot] for old in pivots)
                cuts.append((sum(1 << h for h in keep), cut))
                pivots.append(pivot)
                todo -= keep
                bits = max(bits, cut.bit_length())
                total += 1
            counts[len(cuts)] += 1
            digest.update((repr((r, i, cuts))+'\n').encode())
    print('wins', sorted(wins.items()))
    print('groups', sorted(counts.items()), 'cuts', total, 'bits', bits)
    print('sha256', digest.hexdigest())


if __name__ == '__main__':
    replay(Path(sys.argv[1]))
