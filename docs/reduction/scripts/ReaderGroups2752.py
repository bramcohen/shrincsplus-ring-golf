"""Candidate common declaration scopes. Does not read dependency information."""
from pathlib import Path
from hashlib import sha256
from itertools import combinations

skip = {'ReaderInstalled' + s + '2752' for s in """
ReceiptBound ReceiptBuckets ReceiptIndex ReceiptInduct ReceiptSelect
ReceiptSteps ReceiptSplit OfferOrder OrderBudget OrderTrace Sequence
Win Orders FirstOrder""".split()}


def prefix(p):
    lines = p.read_text().splitlines(keepends=True)
    start = next(i for i, x in enumerate(lines) if x.startswith('namespace '))
    scope = lines[start]
    closing = 'end ' + scope[len('namespace '):]
    if lines.count(scope) != 1 or lines.count(closing) != 1:
        return ()
    out = [scope, closing]
    for x in lines[start+1:]:
        if not x.strip():
            continue
        if not x.startswith(('open ', 'noncomputable section', 'set_option ')):
            break
        if x.rstrip().endswith((',', '(', ' in')) or x.count('(') != x.count(')'):
            break
        out.append(x)
    return tuple(out)


def common(a, b):
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    return a[:i]


def plan():
    groups = {}
    for kind in ('Measure', 'Installed'):
        for p in sorted(Path('src').glob(f'Reader{kind}*2752.lean')):
            if p.stem not in skip:
                groups[p.stem,] = prefix(p), p.stat().st_size, 0
    assert len(groups) == 125 and sum(x[1] for x in groups.values()) == 413134
    while True:
        choices = []
        for x, y in combinations(sorted(groups), 2):
            a, i, v = groups[x]
            b, j, w = groups[y]
            if len(x)+len(y) > 5 or i+j > 24000:
                continue
            shared = common(a,b)
            if not shared:
                continue
            gross = len(''.join(shared).encode()) * (len(x)+len(y)-1)
            gain = gross - v - w - 32
            if gain > 0:
                choices.append((gain,x,y,shared,i+j,gross))
        if not choices:
            return groups
        _, x, y, shared, size, gross = max(choices)
        del groups[x], groups[y]
        groups[tuple(sorted(x+y))] = shared, size, gross


if __name__ == '__main__':
    groups = plan()
    digest = sha256()
    for g, (shared, size, gross) in sorted(groups.items()):
        if len(g) > 1:
            line = ' '.join([str(gross), str(size), *g])
            digest.update((line+'\n').encode())
            print(line)
    gross = sum(x[2] for x in groups.values())
    saved = 125 - len(groups)
    print(digest.hexdigest(), len(groups), saved, gross, gross - 32*saved)
