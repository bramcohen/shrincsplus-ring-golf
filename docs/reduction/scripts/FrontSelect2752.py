"""Re-evaluate integer selection rows from the original literal witnesses."""
import ast
from collections import Counter
from hashlib import sha256
from math import prod
from pathlib import Path
import re
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from FrontPrices2752 import rows

COVER = [206]*17 + [207]*6 + [208]*4 + [209, 211, 214, 217, 220, 224, 227, 227, 225]


def support(k):
    return tuple(i for i, a in enumerate(k) for _ in range(a))


def table(src, u):
    text = (src/f'Uniform2752RetainedSelectionTab{u}.lean').read_text()
    raw = text.split(':= [\n', 1)[1].split('\n\ntheorem', 1)[0]
    tab = ast.literal_eval('['+raw)
    assert len(tab) == len(set(tuple(k) for k, _ in tab)) == 495
    out = []
    for k, terms in tab:
        assert len(k) == 8 and sum(k) <= 4
        grouped = Counter()
        for a, ex in terms:
            assert len(ex) == 8 and sum(ex) <= 4
            grouped[support(ex)] += a
        if not k or not sum(k) or terms:
            out.append((support(k), tuple(grouped.items()), len(terms)))
    return out


def replay(src):
    donors = {}
    for line in (src/'Uniform2752RetainedDonor.lean').read_text().splitlines():
        if m := re.match(r'def donorRow([0-9]+) ', line):
            e = int(m[1])
        if m := re.match(r'  if j = (\d+) then \(if b then (0x\w+) else (0x\w+)\) else', line):
            for b in range(2):
                donors[e, int(m[1]), b] = int(m[3-b], 16)
    tabs = {u: table(src, u) for u in set(COVER)}
    counts = Counter()
    cache = {}
    digest = sha256()
    for e, j, b, _, dates, (_, prices, _, _) in rows(src):
        def date(t):
            return (dates >> (16*t)) & 65535
        for s in range(j+1, 36):
            u = COVER[s]
            Y = tuple(max(32, date(s+9-i), date(s+10-i) if i else 0) for i in range(8))
            D = tuple((donors[e,j,b] >> (26*(10*s+i))) & ((1 << 26)-1) for i in range(10))
            F = (prices >> (89*s)) & ((1 << 89)-1)
            assert date(s) << 97 <= F*D[0] and date(s+1) << 97 <= F*D[1]
            counts['rows'] += 1
            if (u,Y) not in cache:
                mon = {}
                columns = []
                for k, pairs, length in tabs[u]:
                    counts['raw'] += length
                    counts['merged'] += len(pairs)
                    col = 0
                    for ex, coeff in pairs:
                        if ex not in mon:
                            mon[ex] = prod(Y[i] for i in ex)
                        col += coeff * mon[ex]
                    columns.append((k, col))
                counts['mon'] += len(mon)
                cache[u,Y] = columns
            counts['active'] += len(cache[u,Y])
            for k, col in cache[u,Y]:
                if not k:
                    assert ((date(s)+date(s+1)) << 128) + col <= F << 56
                else:
                    assert col << (88+25*len(k)) <= (F * prod(D[2+i] for i in k)) << 144
                digest.update((str(col)+'\n').encode())
    print('rows', counts['rows'], 'column runs', len(cache))
    print('checks', 495*counts['rows'], counts['active'])
    print('terms', counts['raw'], counts['merged'], 'monomials', counts['mon'])
    print('digest', digest.hexdigest())


if __name__ == '__main__':
    replay(Path(sys.argv[1]))
