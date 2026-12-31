"""Source-level operation counts for the retained Front bucket fold."""
import sys
from collections import defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeEarlySieve as s


def inputs():
    columns = defaultdict(list)
    identifiers = {}
    for path, gap in s.short_sets():
        if len(path) == 3 and gap == 0:
            continue
        a, z, first, _ = s.classify(path)
        col = first*7+z+1
        # subs appends the choices containing the current head after the rest.
        # Thus membership of earlier arcs is the more significant bit.
        for rest, ages, mult in sorted(s.delete(path), key=lambda d: tuple(j not in d[0] for j in path)):
            key = rest, ages, mult, col, s.fee(a, z)
            value = 0
            for digit in (*rest, 69, *ages):
                value = 71*value+digit+1
            columns[col].append((value, identifiers.setdefault(key, len(identifiers)), len(rest)+1+len(ages)))
    assert len(identifiers) == 84457 and sum(map(len, columns.values())) == 352211
    return columns


def counts(rows, depth, stop):
    # Two filter passes per split. A leaf tests contains on each suffix
    # until the next equal key, then scans the leaf once per distinct key.
    route = digits = dedup = select = peak = nodes = 0
    probes = 0
    stack = [(depth, rows)]
    while stack:
        d, group = stack.pop()
        n = len(group)
        if not n:
            continue
        if stop < 0:
            for _, key, _ in group[1:]:
                probes += 1
                if key != group[0][1]:
                    break
            else:
                continue
        if d and n > stop:
            nodes += 1
            route += 2*n
            bins = ([], [])
            for entry in group:
                digits += 2*entry[2]
                bins[(entry[0] >> (d-1)) & 1].append(entry)
            stack.extend((d-1, part) for part in bins)
        else:
            peak = max(peak, n)
            after = {}
            for i in reversed(range(n)):
                key = group[i][1]
                dedup += after.get(key, n-1)-i
                after[key] = i
            select += n*len(after)
    return route, digits, dedup, select, peak, nodes, probes


def main():
    columns = inputs()
    print('depth stop route folded-digits contains select max-mixed-leaf splits probes')
    for d, stop in [(10, 0), (12, 0), (14, 0), (16, 0), (18, 0),
                    (14, 4), (14, 8), (14, 16), (14, 32), (12, -1), (14, -1), (16, -1), (18, -1)]:
        values = [counts(rows, d, stop) for rows in columns.values()]
        fields = [(max if i == 4 else sum)(v) for i, v in enumerate(zip(*values))]
        print(d, stop, *fields)
    print('one code per record', sum(x[2] for rows in columns.values() for x in rows))


if __name__ == '__main__':
    main()
