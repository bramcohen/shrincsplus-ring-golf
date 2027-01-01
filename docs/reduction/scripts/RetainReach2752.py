"""Trace the selected retained-price declaration and measure S port dependencies."""
from collections import defaultdict, deque
from hashlib import sha256
import json
from pathlib import Path
import sys

root = Path(sys.argv[1])


def read(name, digest):
    data = (root / name).read_bytes()
    assert sha256(data).hexdigest() == digest
    return data.decode().splitlines()


def trace(files):
    """Replay explicit recorded usages only, without invoking the compiler."""
    module = 'Uniform2752RetainAssembly'
    data = json.loads(files[module].read_bytes())
    name, = [n for n in data['decls'] if n.endswith('.retainOfCommon')]
    queue = deque([(module, name)])
    parent = {(module, name): ('-', '-', 0)}
    graph = {}
    while queue:
        mod, decl = queue.popleft()
        yield ' '.join(map(str, (mod, decl, *parent[mod, decl]))) + '\n'
        if mod not in graph:
            refs = json.loads(files[mod].read_bytes())['references']
            children = defaultdict(list)
            for ref, values in refs.items():
                c = json.loads(ref).get('c')
                if c and c.get('m') in files:
                    for u in values.get('usages') or []:
                        if len(u) > 4 and u[4]:
                            children[u[4]].append(((c['m'], c['n']), u[0]+1))
            graph[mod] = children
        for child, line in graph[mod][decl]:
            if child not in parent:
                parent[child] = mod, decl, line
                queue.append(child)


pin = '31bd86cf0710bddb799014b3062e29bb83b9f741a685636490ff505dc51d1d3a'
if len(sys.argv) > 2:
    files = {}
    for table in sys.argv[2:]:
        for row in Path(table).read_text().splitlines():
            n, _, path, *_ = row.split('\t')
            assert n not in files
            files[n] = Path(path)
    data = ''.join(trace(files)).encode()
    assert sha256(data).hexdigest() == pin
    lines = data.decode().splitlines()
else:
    lines = read('single-trace', pin)
graph = read('graph.tsv', 'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc')
deps = {n: ds for n, *ds in map(str.split, graph)}
report = read('dead3-0618.json', '96960b74958c11762397813307287bce39482737771453a7bcc9ce65f073eb67')
snap = json.loads('\n'.join(report))
parents = {(n, d): (m, a, int(i)) for n, d, m, a, i in map(str.split, lines)}
mods = {n for n, d in parents}
assert len(mods) == 1772 and len(parents) == 61106
empty = mods.intersection(snap['empty_modules'])
for prefix in ('', 'Uniform2754RimArithmeticFusion', 'Uniform2754ChainRimHist'):
    group = {n for n in empty if n.startswith(prefix)}
    print(prefix or 'all', len(group), sum(snap['per_module'][n][0] for n in group))
for target in ('Fusion.completed34', 'ChainRim.shelf', 'HistU16B8N1.catalogue'):
    item, = [k for k in parents if k[1].endswith('.' + target)]
    while item in parents:
        n, d, i = parents[item]
        print(item[0], item[1].split('.')[-1], 'from line', i)
        item = n, d


def closure(seeds):
    todo, seen = list(seeds), set()
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(deps[n])
    return seen


for group, key in [
    ('rim', 'aa65312f7a7bac84167c15ff047a4c0ac79166c8aa0ed0764e6026ce911197e9'),
    ('fusion', 'ba85ba592a2181f16114e92d80ef835a3609578fc21f6ee8160a165891258aea'),
    ('chain', '32883c128014e53983e8388a56d89c17ec6e06dc9979913111dea225d08b2de2'),
]:
    table = read('provenance/' + group + '.tsv', key)
    targets = {row.split()[0] for row in table[1:]}
    linked = targets & mods
    reached = targets & closure(linked)
    print(group, len(targets), len(linked), len(reached))
    for seed in ('ShrinkTrimComplete2752', 'Uniform2754ChainRimAccepted', 'Uniform2754ChainRimBooks'):
        print(seed, len(targets & closure([seed])))
    if group == 'chain':
        assert reached == targets & closure(['Uniform2754ChainRimBooks'])
        subset = [table[0]] + [line for line in table[1:] if line.split()[0] in reached]
        print('chain subset', sha256(('\n'.join(subset) + '\n').encode()).hexdigest())
    if group == 'rim':
        assert targets - closure(['Uniform2754ChainRimAccepted']) == {'Uniform2754HighSourceOrbitPrices'}
