"""Candidate common declaration scopes. Does not read dependency information."""
from pathlib import PurePosixPath
import io
import subprocess
import tarfile
from hashlib import sha256
from itertools import combinations

skip = {'ReaderInstalled' + s + '2752' for s in """
ReceiptBound ReceiptBuckets ReceiptIndex ReceiptInduct ReceiptSelect
ReceiptSteps ReceiptSplit OfferOrder OrderBudget OrderTrace Sequence
Win Orders FirstOrder""".split()}


def prefix(data):
    lines = data.decode().splitlines(keepends=True)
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
    archive = subprocess.check_output([
        "git", "archive", "113930c70915d27987adb075cce456f6b809adfa",
        "src/ReaderMeasure*2752.lean", "src/ReaderInstalled*2752.lean",
    ])
    with tarfile.open(fileobj=io.BytesIO(archive)) as files:
        for entry in files:
            name = PurePosixPath(entry.name).stem
            if entry.isfile() and name not in skip:
                data = files.extractfile(entry).read()
                groups[name,] = prefix(data), len(data), 0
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
