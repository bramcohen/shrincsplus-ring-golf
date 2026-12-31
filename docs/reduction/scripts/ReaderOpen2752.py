"""Scope-only comparison. Usage: python3 -I -B ReaderOpen2752.py sizes.tsv window780.tsv."""
import csv
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys


def candidates(path):
    raw = Path(path).read_bytes()
    assert sha256(raw).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    sizes = {r['module']: int(r['bytes']) for r in csv.DictReader(raw.decode().splitlines(), delimiter='\t')
             if r['origin'] == 'src' and not re.search(
                 'FullLow|EBank|Eval|CachedRows|EndExact|FusionEarly|EndIntervalFresh|Step|Rad|Bank|'
                 'Reader|Transport|Product|SignLog|'
                 'FinalPProduct|SaltReader|Alias29Check|^Uniform2754(?:Load|Certified|Replay|Final|Ledger|HeaderLedger|PairedLowSix|TightLedger|RaisedLedger|Remaining|Limited|RetainedLedger|ChainBins)', r['module'])}
    tree = subprocess.check_output(['git', 'ls-tree', '-rl', '445934e31', 'src/'])
    for line in tree.splitlines():
        _, _, oid, length, name = line.split(maxsplit=4)
        m = name.decode()[4:-5]
        if sizes.get(m) == int(length):
            yield m, int(length), oid


def head(data):
    found = False
    depth = 0
    out = []
    for raw in data.splitlines(keepends=True):
        if depth or b'/-' in raw:
            depth += raw.count(b'/-')-raw.count(b'-/')
            if found or depth < 0:
                break
            continue
        if not found:
            if not raw.startswith(b'namespace '):
                continue
            found = True
        if not raw.strip():
            continue
        if not raw.startswith((b'namespace ', b'open ', b'set_option ', b'noncomputable section')):
            break
        if (b'--' in raw or b'/-' in raw or raw.count(b'(') != raw.count(b')')
                or raw.rstrip().endswith((b' in', b','))):
            break
        if raw.startswith(b'open ') and not re.fullmatch(rb'open [A-Za-z0-9_.() ]+\n', raw):
            break
        if raw.startswith(b'set_option ') and not re.fullmatch(rb'set_option [A-Za-z0-9_.]+ (?:true|false|[0-9]+)\n', raw):
            break
        out.append(raw)
    return tuple(out)


def source(path):
    with subprocess.Popen(['git', 'cat-file', '--batch'], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as git:
        for m, n, oid in candidates(path):
            git.stdin.write(oid + b'\n')
            git.stdin.flush()
            assert git.stdout.readline().split() == [oid, b'blob', str(n).encode()]
            prefix = head(git.stdout.read(n))
            assert git.stdout.read(1) == b'\n'
            if prefix:
                yield prefix, m, n
        git.stdin.close()


def common(a, b):
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    return a[:i]


def groups(rows, limit):
    value = [0]
    choices = []
    for i, (pre, _, _) in enumerate(rows):
        pick = value[-1], i, ()
        total = 0
        for j in range(i, max(-1, i-limit), -1):
            a, _, n = rows[j]
            total += n
            if total > 65536:
                break
            pre = common(pre, a)
            unit = sum(len(l) for l in pre if l.startswith((b'open ', b'set_option ')))
            gain = (i-j)*(unit-32)
            if value[j]+gain > pick[0]:
                pick = value[j]+gain, j, pre
        value.append(pick[0])
        choices.append(pick[1:])
    end = len(rows)
    while end:
        j, pre = choices[end-1]
        if j+1 < end:
            yield pre, [m for _, m, _ in rows[j:end]]
        end = j


def report(blocks, limit):
    digest = sha256()
    count = Counter()
    for pre, modules in (g for rows in blocks for g in groups(rows, limit)):
        repeats = len(modules)-1
        op, opt = (repeats*sum(len(l) for l in pre if l.startswith(cmd))
                   for cmd in (b'open ', b'set_option '))
        net = op+opt-32*repeats
        count.update(groups=1, repeats=repeats, opens=op, options=opt, net=net)
        if str(limit) in sys.argv[3:]:
            print(net, *modules)
        digest.update((' '.join([str(op), str(opt), *modules])+'\n').encode())
    print(limit, dict(count), digest.hexdigest())


if __name__ == '__main__':
    lookup = {m: (pre, m, n) for pre, m, n in source(sys.argv[1])}
    raw = Path(sys.argv[2]).read_bytes()
    assert sha256(raw).hexdigest() == '6a73152d19401fac81cf8dbbd7ab89f7e227bf616146ee553b949c0f8d312359'
    blocks = [[lookup.get(m, ((), m, 0)) for m in l.split()[1:]] for l in raw.decode().splitlines()]
    names = [m for block in blocks for _, m, _ in block]
    assert len(blocks) == 780 and len(names) == len(set(names))
    print(len(lookup), len(names), sum(n for block in blocks for _, _, n in block))
    for limit in (2, 5, 10, 20):
        report(blocks, limit)
