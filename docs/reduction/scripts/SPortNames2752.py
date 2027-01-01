"""Check spelling across proposed import substitutions from recorded references."""
from collections import defaultdict
from hashlib import sha1, sha256
from pathlib import Path
import json
import re
import sys

root, index = map(Path, sys.argv[1:])


def rows(name, pin):
    raw = (root / name).read_bytes()
    assert sha256(raw).hexdigest() == pin
    return [line.split() for line in raw.decode().splitlines()]


tasks = rows('provenance/tasks.tsv', '12b3e5e2b2604671ea71c62872173c51a76cea00a6291b48ca436e6f3eb49af2')[1:]
graph = rows('graph.tsv', 'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc')
deps = {n: ds for n, *ds in graph}
redirect = {r[12]: r[13] for r in tasks if r[1] == 'REDIRECT'}
closed = {r[0] for r in tasks if r[4].startswith('7c68225eb') and r[5] != r[0]
          and 'RimArithmetic' in r[0]}
names = {}
for r in tasks:
    if r[1] not in ('ADD', 'RECONCILE'):
        continue
    data = (root / 'supplier-blobs' / r[6]).read_bytes()
    assert sha1(b'blob %d\0' % len(data) + data).hexdigest() == r[6]
    source = data.decode()
    found = re.findall(r"\b(?:theorem|lemma|def|abbrev|structure|inductive|alias)\s+([\w.']+)", source)
    names[r[0]] = {x.split('.')[-1] for x in found}
    if r[0] in closed:
        assert re.search(r'^namespace .*\.Closed(AB|Banks|Tables)$', source, re.M)
    if r[0] == 'Alias29SearchRows':
        assert 'structure Jn where\n  (b C B yn yu E0 E1 R0 R : ℕ)' in source
        assert 'inductive Pl\n  | nil\n  | cons ' in source
        names[r[0]].update(('nil', 'cons'))
        names[r[0]].update('b C B yn yu E0 E1 R0 R'.split())


def suppliers(n):
    todo, seen = [n], set()
    while todo:
        current = todo.pop()
        if current not in seen:
            seen.add(current)
            todo.extend(d for d in deps[current] if d in names)
    return set().union(*(names.get(d, set()) for d in seen))


used = defaultdict(set)
rim = defaultdict(set)
for line in index.read_text().splitlines():
    n, _, il, *_ = line.split('\t')
    if il == '-' or n not in deps or n in closed:
        continue
    for ref, value in json.loads(Path(il).read_bytes())['references'].items():
        c = json.loads(ref).get('c')
        if not c or not value.get('usages'):
            continue
        key = c['m'], c['n'].split('.')[-1]
        if key[0] in redirect and n not in names:
            used[key].add(n)
        if key[0] in closed:
            rim[key].add(n)
assert len(closed) == 15 and len(rim) == 41
assert all(a in names[n] for n, a in rim)
records = ''.join(' '.join([n, a, *sorted(used[n, a])]) + '\n' for n, a in sorted(used))
assert sha256(records.encode()).hexdigest() == 'd0e0bce58e46c364f42aae81002f95e4760796290e9f7cfe847df2c878313a5c'
available = {n: suppliers(t) for n, t in redirect.items()}
unmatched = [(n, a) for n, a in used if a not in available[n]]
assert unmatched == [('Uniform2754RimArithmeticFusionCompleted34', 'completed34')]
assert 'completed34_by_rows' in names['ShrinkTrimComplete2752']
print(len(redirect), len({n for n, _ in used}), len(used), unmatched)
print('closed headers', len(closed), len(rim))
