"""Measure signer source dependencies at pinned commits without a checkout or Lean build."""
import csv
import io
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / 'tools'))
from build import EXTERNAL_ROOTS, header_imports

BASE = '7861ba0a8'
WALK = 'df3dfa691'
ENTRY = 'SignLogOwnerComplete2752'
FLOOR = ('SignCallFloor2752', 'SignLogBootComplete2752')
LOCAL = 'SignLogCapLocalWitness2752'
SECURITY = 'SecurityClose2752'


def combined_imports(graph, groups, slots, expanded, charge):
    """Reduce local edges in topological order. Preserve all external names."""
    from hashlib import sha256
    assert sha256(graph.read_bytes()).hexdigest() == (
        'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc')
    local = dict(slots)
    local.update({m: f'W{i:03}' for i, group in enumerate(groups) for m in group})
    adj = {k: set() for k in local.values()}
    for row in graph.read_text().splitlines():
        m, *ds = row.split()
        adj[local[m]].update(local[d] for d in ds if local[d] != local[m])
    for group in groups:
        for m in group:
            adj[local[m]].update(local[d] for d in expanded(m) if d in local and local[d] != local[m])
    reach = {}
    counts = {}
    for k, edges in adj.items():
        indirect = set().union(*(reach[d] for d in edges))
        keep = edges - indirect
        reach[k] = edges | indirect
        assert reach[k] == keep | set().union(*(reach[d] for d in keep))
        for tag in 'BW':
            old = {d for d in edges if d.startswith(tag)}
            if old:
                pair = counts.setdefault(k[0]+tag, [0, 0])
                pair[0] += charge(old)
                pair[1] += charge(old & keep)
    print('combined-imports', len(groups), counts)


def sweep(groups, expanded, slots, charge, sample, graph):
    """Greedy splits preserving module order. Costs in hundredths of a CPU second."""
    from collections import Counter
    from decimal import Decimal
    from hashlib import sha256

    rows = [s for s in sample.read_text().splitlines() if s.count('\t') == 7]
    assert sha256(('\n'.join(rows)+'\n').encode()).hexdigest() == (
        'ddda899808896493c049cde4b53fa813e3a2d4f4ec12a6c2b0c6f7bfc54efaf6')
    cpu = Counter({m: max(0, int(Decimal(c)*100)-576)
                   for m, _, c, *_ in (r.split() for r in rows)})
    orig = {m: i for i, group in enumerate(groups) for m in group}
    deps = {m: set(expanded(m)) for m in orig}
    pos = {m: i for i, m in enumerate(orig)}
    assert all(pos[d] < pos[m] for m in orig for d in deps[m] if d in orig)
    before = {m: deps[m] & orig.keys() for m in orig}
    after = {m: set() for m in orig}
    for m in orig:
        for d in before[m]:
            after[d].add(m)

    def elapsed(keys, groups, costs, tail, pred):
        # Two single-thread jobs, exclusive access for every piece of original W055.
        done, running, pending = set(), {}, set(keys)
        solo = {i for i in keys if orig[groups[i][0]] == 55}
        t = 0
        while pending or running:
            for i in sorted(list(running)):
                if running[i] == t:
                    done.add(i)
                    del running[i]
            ready = sorted((i for i in pending if pred[i] <= done), key=lambda i: (-tail[i], i))
            for i in ready:
                if len(running) == 2 or (running and (i in solo or solo.intersection(running))):
                    break
                running[i] = t+costs[i]
                pending.remove(i)
            t = min(running.values(), default=t)
        return t

    for step in range(17):
        keys = range(len(groups))
        index = {m: i for i, group in enumerate(groups) for m in group}
        costs = [576+sum(cpu[m] for m in group) for group in groups]
        imports = [{index[d] if d in index else slots.get(d, d)
                    for m in group for d in deps[m]} - {i} for i, group in enumerate(groups)]
        size = sum(charge(f'W{x:03}' if isinstance(x, int) else x for x in row)
                   for row in imports)
        pred = [{x for x in row if isinstance(x, int)} for row in imports]
        # Retain all external and S imports. Drop W edges already covered by a sibling.
        reach = {}
        reduced = {}
        for i in keys:
            indirect = set().union(*(reach[j] for j in pred[i]))
            reduced[i] = pred[i] - indirect
            reach[i] = indirect | pred[i]
            assert reach[i] == reduced[i] | set().union(*(reach[j] for j in reduced[i]))
        saved = 12*sum(len(pred[i])-len(reduced[i]) for i in keys)
        succ = [set() for _ in keys]
        for i in keys:
            for d in pred[i]:
                succ[d].add(i)
        finish = {}
        tail = {}
        for i in keys:
            finish[i] = costs[i]+max((finish[d] for d in pred[i]), default=0)
        for i in reversed(keys):
            tail[i] = costs[i]+max((tail[d] for d in succ[i]), default=0)
        chain = max(finish.values())
        if not step:
            base = size
            assert chain == 482883 and sum(costs) == 532804
        else:
            assert chain == expected
        t = elapsed(keys, groups, costs, tail, pred)
        if step in (0, 4, 16):
            combined_imports(graph, groups, slots, expanded, charge)
            # Hold selected cuts fixed. Fractions follow FullScope2752 at 09e8e20a4.
            # The second scenario protects launch CPU from both deferral and replay.
            for fixed in (False, True):
                for removed, phase in ((45, 15), (30, 30), (15, 100)):
                    startup = 576 if fixed else 0
                    packaged = [100*startup+(c-startup)*(100-removed) for c in costs]
                    rem = {}
                    for i in reversed(keys):
                        rem[i] = packaged[i]+max((rem[d] for d in succ[i]), default=0)
                    wall = elapsed(keys, groups, packaged, rem, pred)
                    serial = phase*(sum(costs)-startup*len(groups))
                    times = [sum(packaged), wall, serial, sum(packaged)+2*serial, wall+2*serial]
                    print('phases', len(groups), 'fixed' if fixed else 'all', removed, phase,
                          *(f'{v/10000:.4f}' for v in times), 'allowance', 40*len(groups))
            for unknown in (576, 1152):
                alt = [costs[i]+unknown*sum(m not in cpu for m in groups[i]) for i in keys]
                rem = {}
                for i in reversed(keys):
                    rem[i] = alt[i]+max((rem[d] for d in succ[i]), default=0)
                print('stress', step, unknown/100, elapsed(keys, groups, alt, rem, pred)/100)
        print('split', step, 'bytes', size-base, 'cpu', sum(costs)/100,
              'chain', chain/100, 'two', t/100, 'prune', saved)
        if step == 16:
            break
        # Every improved path maximum requires cutting a critical vertex.
        choices = []
        for i in keys:
            if finish[i]+tail[i]-costs[i] != chain or len(groups[i]) < 2:
                continue
            bypass = {}
            for j in keys:
                if j != i:
                    bypass[j] = costs[j]+max((bypass[d] for d in pred[j] if d != i), default=0)
            other = max(bypass.values())
            group = groups[i]
            ins = [max((finish[index[d]] for d in before[m] if index[d] != i), default=0)
                   for m in group]
            outs = [max((tail[index[d]] for d in after[m] if index[d] != i), default=0)
                    for m in group]
            for cut in range(1, len(group)):
                left, right = group[:cut], group[cut:]
                a = max(ins[:cut])+576+sum(cpu[m] for m in left)
                cross = any(before[m].intersection(left) for m in right)
                b = max(max(ins[cut:]), a if cross else 0)+576+sum(cpu[m] for m in right)
                choices.append((max(other, a+max(outs[:cut]), b+max(outs[cut:])), i, cut))
        if not choices or min(choices)[0] >= chain:
            break
        expected, i, cut = min(choices)
        group = groups[i]
        print('before', orig[group[0]], group[cut])
        groups[i:i+1] = [group[:cut], group[cut:]]


def git(*args):
    return subprocess.check_output(['git', *args], cwd=ROOT).decode()


def sources(ref):
    result = {}
    for row in git('ls-tree', '-r', ref, 'src').splitlines():
        meta, path = row.split('\t', 1)
        if path.endswith('.lean'):
            result[path[4:-5].replace('/', '.')] = meta.split()[2]
    return result


def measurements(closure, files, folder):
    """Compare source-identical modules only. Dependency and compiler states may differ."""
    import re
    jobs = {
        'P-20261229T232229-primary-capsplit2': '9c1dd1ff6',
        'P-20261230T032701-primary-capsplit3': '9c1dd1ff6',
        'P-20261230T150400-primary-a5lower2': '2d983209f',
    }
    import decimal
    times = {}
    rss = {}
    for job, ref in jobs.items():
        done = sources(ref)
        for log in sorted((folder / job).glob('*.log')):
            mod = log.stem
            if mod not in closure or files[mod] != done.get(mod):
                continue
            data = log.read_bytes()
            seconds = re.findall(rb'([0-9.]+)\s+real\s+', data)
            sizes = re.findall(rb'(\d+)\s+maximum resident set size', data)
            if not sizes or not seconds:
                continue
            peak = max(map(int, sizes))
            rss[mod] = max(rss.get(mod, 0), peak)
            if not log.with_suffix('.olean').exists() or b'error:' in data or b'error(' in data:
                continue
            duration = sum(decimal.Decimal(s.decode()) for s in seconds)
            times[mod] = min(times.get(mod, duration), duration)
    print('time samples', len(times), 'serial real seconds', sum(times.values()))
    print('rss samples', len(rss), 'max', max(((s, m) for m, s in rss.items()), default=None))
    print('untimed', len(closure - times.keys()))
    print('missing peaks', len(closure - rss.keys()))
    return times, rss


def census(files, excluded, get, walk, roots, cuts=False):
    """Static source projection. Pin the original table so later rows cannot change it."""
    import collections
    pin = '8b8208eba' if cuts else 'ca560c8be'
    rows = git('show', pin + ':docs/reduction/StepCensusA52752.md')
    refs = collections.defaultdict(set)
    for line in rows.splitlines():
        if line.startswith('| 7') and '.lean' in line.split('|')[8]:
            _, ref, path, *_ = line.split('|')[8].split()
            assert path.endswith('.lean')
            refs[path[:-5]].add('5f12e83796' if ref == '5f12e8379' else ref)
    revisions = [BASE, '5f12e83796', WALK, 'd4afffb0a', 'ccebffd66', '86debc546',
                 '06ca3c7e4', '9b5586cc3']
    trees = {r: sources(r) for r in revisions}
    origin = {}
    for r in revisions:
        for m in trees[r]:
            if m not in excluded:
                origin.setdefault(m, r)
    for m, cited in refs.items():
        if len({trees[r][m] for r in cited}) > 1:
            print("conflicting citations", m, *sorted(cited))
        origin[m] = next(r for r in revisions if r in cited)
    for m in trees[revisions[1]]:
        if m.startswith('SignLogA5') and (not cuts or m not in refs):
            origin[m] = revisions[1]
    files.clear()
    files.update({m: trees[r][m] for m, r in origin.items()})
    changed = sorted(m for m in refs if files[m] != trees[BASE].get(m))
    print('direct', len(refs), 'different or absent at BASE', len(changed), *changed)
    for m, cited in refs.items():
        if all(files[m] != trees[r][m] for r in cited):
            print('overrides citation', m)
    if cuts:
        return set(roots).union(refs, [SECURITY, 'SecurityBands2752'])
    security, holes = walk([SECURITY])
    base_holes = holes & excluded.keys()

    def tally(title, names):
        print(title, len(names), sum(get(m)[0] for m in names))

    def show(label, names):
        mods, gaps = walk(names)
        missing = gaps - excluded.keys()
        tables = (gaps & excluded.keys()) - base_holes
        print(label, 'additional tables', len(tables), sum(excluded[m] for m in tables),
              'unknown', len(missing), *sorted(missing))
        tally('gross', mods)
        tally('added', mods - security)
        return mods - security

    show('security', [SECURITY])
    show('call floor', FLOOR[:1])
    show('boot', FLOOR[1:])
    show('owner', roots[:1])
    show('local', roots[-1:])
    core = show('four roots', roots)
    extra = show('all citations plus four roots', set(refs).union(roots))
    tally('additional evidence', extra - core)
    tally("additional low tables", {m for m in extra - core if m.startswith("Uniform2752LowTables")})
    rest = set(roots) | {m for m in refs if not m.startswith("Uniform2752LowTables")}
    show("without six low table citations", rest)
    tally("security files changed versus BASE", {m for m in security if files[m] != trees[BASE].get(m)})
    tally("all Sign modules", {m for m in extra if m.startswith("Sign")})
    for m in sorted(refs):
        if m in extra - core:
            mods = walk([m])[0] - security - core
            if any(x.startswith("Uniform2752LowTables") for x in mods):
                tally("reaches low tables " + m, mods)
    for m in sorted(extra - core, key=lambda m: (-get(m)[0], m))[:10]:
        print(m, get(m)[0])
    tally("without group 3.1 prefixes", {m for m in extra if not m.startswith(
        ("SignMenu", "ReaderPhysical", "ReaderOwner", "ReaderMenu"))})
    for tag in ('SignMenu', 'ReaderPhysical', 'ReaderOwner', 'ReaderMenu',
                'SignLogA5', 'SignLogCap'):
        tally(tag, {m for m in extra if m.startswith(tag)})
    for r in revisions:
        tally(r, {m for m in extra if origin[m] == r})
    if '--ledger' in sys.argv:
        ledger(extra, files, get, roots, Path(sys.argv[2]))
    if '--paths' in sys.argv:
        for m in sorted(extra):
            print('path', m, files[m], origin[m], get(m)[0], sep='\t')
    return extra


def ledger(extra, files, get, roots, folder):
    """Assign shared sources once to their nearest citation in the signer increment."""
    from collections import defaultdict, deque
    from decimal import Decimal
    from statistics import median

    times, rss = measurements(extra, files, folder)
    if not times:
        raise ValueError('pass the shared builds directory before --ledger')
    queue = deque()
    table = git('show', '7525471ec:docs/reduction/StepCensusA52752.md')
    for line in table.splitlines():
        if not line.startswith('| 7'):
            continue
        fields = line.split('|')
        row, proof = fields[1].strip(), fields[8].split()[2]
        if proof.endswith('.lean'):
            queue.append((proof[:-5], row))
    queue.extend(zip(roots, ('7.2', '7.6', '7.6.1', '7.7')))
    owner = {}
    while queue:
        m, row = queue.popleft()
        if m not in extra or m in owner:
            continue
        owner[m] = row
        queue.extend((child, row) for child in get(m)[1])
    assert owner.keys() == extra

    def group(m):
        if m.startswith(('SignMenu', 'ReaderPhysical', 'ReaderMenu', 'ReaderOwner')):
            return '3.1'
        if m.startswith('Uniform2752LowTables'):
            return '7.8.5.5.' + str(3-int(m[len('Uniform2752LowTables')]))
        row = owner[m]
        return '.'.join(row.split('.')[:2])

    groups = defaultdict(set)
    for m in owner:
        groups[group(m)].add(m)
    seconds = median(times.values())
    peak = max(rss.values())
    print('median', seconds, 'observed peak GiB', Decimal(peak)/2**30)
    print('row files bytes timed seconds missing planning_seconds peaks sample_peak_GiB')
    def report(row, modules):
        sampled = modules & times.keys()
        peaks = modules & rss.keys()
        elapsed = sum((times[m] for m in sampled), Decimal(0))
        missing = len(modules - sampled)
        high = max((rss[m] for m in peaks), default=0)
        est = elapsed + missing*seconds
        print(row, len(modules), sum(get(m)[0] for m in modules), len(sampled), elapsed,
              missing, est, len(peaks), round(Decimal(high)/2**30, 4) if peaks else '?')
    for row in sorted(groups):
        report(row, groups[row])
    report('all', extra)
    report('W2', extra - groups['3.1'])
    report('7.8-total', {m for m in extra if group(m).startswith('7.8')})
    for prefix in ('SignLogCapWalk', 'SignLogCapIssue', 'SignLogA5', 'SignLogCapMoment',
                   'SignLogCapMeter', 'SignLogCapReserve', 'SignIssueWire', 'SignLogCapBoot'):
        report(prefix, {m for m in extra if m.startswith(prefix)})
    if '--assignments' in sys.argv:
        for m in sorted(extra):
            print('assignment', group(m), owner[m], m, files[m], get(m)[0], times.get(m, '?'),
                  rss.get(m, '?'), sep='\t')


def check_leaf_clients(files, get, kept):
    """Static screen for named uses. Does not test implicit instances or elaboration."""
    import re
    clients = {'Uniform2752JoinLeafFlags'}
    while True:
        more = {m for m in kept if m not in clients and clients.intersection(get(m)[1])}
        if not more:
            break
        clients.update(more)
    names = re.compile(r'\b(?:LeafFlags|LeafDet|leafFunction|leafFlags|leafDet|triple9|'
                       r'tripleBase|JoinSweep|JoinHeap|JoinProducer|JoinTip|JoinRecover|'
                       r'JoinClean|JoinReplay|JoinRows|layer_count|Seeded)\b')
    boundary = 'namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall\n'
    with subprocess.Popen(['git', 'cat-file', '--batch'], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as reader:
        for m in sorted(clients):
            reader.stdin.write((files[m] + '\n').encode())
            reader.stdin.flush()
            sha, kind, length = reader.stdout.readline().split()
            if sha.decode() != files[m] or kind != b'blob':
                raise ValueError(m)
            src = reader.stdout.read(int(length)).decode()
            if reader.stdout.read(1) != b'\n':
                raise EOFError(m)
            if m in {'Uniform2752JoinLeafFlags', 'Uniform2752JoinLeafDetLeaf'}:
                if boundary not in src:
                    raise ValueError(m)
                src = src.split(boundary, 1)[0]
            hits = names.findall(re.sub(r'/-.*?-/|--[^\n]*', '', src, flags=re.S))
            if hits:
                raise ValueError((m, sorted(set(hits))))
        reader.stdin.close()
    print('leaf clients screened', len(clients))


def boundary(files, get, roots, initial, redirects, folder):
    """Only charge dependencies before the first projected module on each path."""
    import hashlib
    import re
    from collections import Counter
    manifest = folder / 'sizes.tsv'
    if hashlib.sha256(manifest.read_bytes()).hexdigest() != (
            '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'):
        raise ValueError('S manifest changed')
    sizes = {m: int(n) for m, n, _ in (line.split('\t') for line in
                                      manifest.read_text().splitlines()[1:])}

    def reach(names, edges):
        pending = list(names)
        seen, boundary, missing = set(), set(), set()
        while pending:
            m = pending.pop()
            if m in sizes:
                boundary.add(m)
            elif m in seen or m.partition('.')[0] in EXTERNAL_ROOTS:
                continue
            elif m not in files:
                missing.add(m)
            else:
                seen.add(m)
                pending.extend(edges.get((m, d), d) for d in get(m)[1])
        if missing:
            raise ValueError(sorted(missing))
        return seen, boundary

    def total(modules):
        return sum(get(m)[0] for m in modules)

    def report(label, names, edges=redirects):
        modules, hits = reach(names, edges)
        changed = {m for m in hits if m not in files or get(m)[0] != sizes[m]}
        print(label, len(modules), total(modules), 'boundary', len(hits),
              'different size or absent', len(changed), sorted(changed))
        return modules

    four = (ENTRY, *FLOOR, LOCAL)
    before = report('raw-four', four, {})
    raw = report('raw-cited', initial, {})
    owner = report('owner', [ENTRY])
    report('boot-floor', FLOOR)
    report('local', [LOCAL])
    core = report('four', four)
    all_mods = report('cited', roots)
    print('savings-four', len(before - core), total(before)-total(core))
    print('savings-cited', len(raw - all_mods), total(raw)-total(all_mods))
    print('citations-beyond-four', len(all_mods-core), total(all_mods-core))
    print('low-tables', total({m for m in all_mods if m.startswith('Uniform2752LowTables')}))
    used = set()
    for tag in ['BootComplete', 'S11Complete', 'UpperAssembly', 'OwnerReferenceCarry',
                'OwnerPhysical', 'OwnerComplete']:
        inc = reach(['SignLog' + tag + '2752'], redirects)[0] - used
        print('add', tag, len(inc), total(inc))
        used.update(inc)
    if used != owner:
        raise ValueError('unexpected owner path')
    if '--upper' in sys.argv:
        def avoid(blocked):
            todo, seen = list(four), set()
            while todo:
                m = todo.pop()
                if m in seen or m in blocked or m not in core:
                    continue
                seen.add(m)
                todo.extend(redirects.get((m, d), d) for d in get(m)[1])
            return seen

        upper = 'SignLogUpperAssembly2752'
        carry = 'SignLogOwnerReferenceCarry2752'
        a, b = [reach([m], redirects)[0] for m in [upper, carry]]
        assert b-a == {carry}
        for group in [a, b, a & b, a-b, b-a]:
            print('upper-set', len(group), total(group))
        for tag in ('Segments', 'IssueStages', 'RetryPrefix'):
            clients = {'SignLog' + tag + '2752'}
            previous = 0
            while len(clients) > previous:
                previous = len(clients)
                clients |= {m for m in owner if any(redirects.get((m, d), d) in clients
                                                    for d in get(m)[1])}
            print('upper-clients', tag, len(clients), total(clients))
        pair, divisor, recorded = ['SignLogUpper' + tag + '2752'
                                   for tag in ('Pair', 'Divisor', 'Recorded')]
        # A replacement for Recorded retaining both direct Pair dependencies.
        assert list(get(recorded)[1]) == [divisor]
        assert list(get(divisor)[1]) == [pair]
        gone = core - avoid({pair, divisor}) - reach(get(pair)[1], redirects)[0]
        print('upper-modulo', sorted(gone), total(gone))
        for other in [set(), {*FLOOR, LOCAL, 'SignLogS11Complete2752', 'SignLogOwnerPhysical2752'}]:
            for cut in [set(), {upper}, {carry}, {upper, carry}]:
                mods = avoid(other | cut)
                print('upper-avoid', len(other), sorted(cut), len(mods), total(mods))

    def bypass():
        from functools import cache
        skip = set(Path(__file__).with_name('SignerBypass2752.txt').read_text().split())
        assert len(skip) == 58 and skip <= owner and not skip & roots

        def direct(m):
            return {redirects.get((m, d), d) for d in get(m)[1]}

        @cache
        def frontier(m):
            if m not in skip:
                return {m}
            return set().union(*(frontier(d) for d in direct(m)))

        def expanded(m):
            if m not in owner or m in skip:
                return direct(m)
            return set().union(*(frontier(d) for d in direct(m)))

        def walk(names):
            todo = list(names)
            seen, hits = set(), set()
            while todo:
                m = todo.pop()
                if m in sizes:
                    hits.add(m)
                elif m not in seen and m in all_mods:
                    seen.add(m)
                    todo.extend(expanded(m))
            return seen, hits

        def charge(ds):
            return sum(len(f'import {d}\n'.encode()) for d in ds)

        change = 0
        for m in sorted(owner - skip):
            ds, new = direct(m), expanded(m)
            if ds != new:
                change += charge(new) - charge(ds)
                if '--edits' in sys.argv:
                    print('replace', m, *sorted(ds-new), 'with', *sorted(new-ds))
        for label, names in [('owner', [ENTRY]), ('four', four), ('cited', roots)]:
            old, hits = reach(names, redirects)
            new, ends = walk(names)
            assert hits == ends and old - skip <= new <= old
            print('bypass', label, len(new), total(new)+change, 'gross', total(old-new),
                  'imports', change, 'net', total(old-new)-change, 'retained', sorted(new & skip))
        for m in sorted(skip):
            print('bypass-path', m, files[m], get(m)[0], sep='\t')

        return skip, expanded, charge, change

    if '--bypass' in sys.argv:
        skip, expanded, charge, change = bypass()

    def bundles(window):
        if hashlib.sha256(window.read_bytes()).hexdigest() != (
                '6a73152d19401fac81cf8dbbd7ab89f7e227bf616146ee553b949c0f8d312359'):
            raise ValueError('S bundles changed')
        slots = {}
        for row in window.read_text().splitlines():
            name, *members = row.split()
            for m in members:
                assert m not in slots
                slots[m] = name
        assert slots.keys() == sizes.keys() and len(set(slots.values())) == 780
        order, active, deps = [], set(), {}

        def visit(m):
            if m in active:
                raise ValueError('cycle at ' + m)
            if m in deps or m not in all_mods:
                return
            active.add(m)
            ds = sorted({redirects.get((m, d), d) for d in get(m)[1]})
            for d in ds:
                visit(d)
            deps[m] = ds
            order.append(m)
            active.remove(m)

        def price(label):
            imports = sum(len(('import ' + d + '\n').encode()) for m in order for d in get(m)[1])
            base = total(order)
            for cap in (12, 16, 20, 24, 32):
                groups = []
                for m in order:
                    if not groups or len(groups[-1]) >= cap or total(groups[-1]) + get(m)[0] > 131072:
                        groups.append([])
                    groups[-1].append(m)
                owner_id = slots.copy()
                emitted = []
                for i, group in enumerate(groups):
                    key = f'W{i:03}'
                    owner_id.update(dict.fromkeys(group, key))
                    needs = {owner_id.get(d, d) for m in group for d in deps[m]} - {key}
                    assert all(d in owner_id or d.partition('.')[0] in EXTERNAL_ROOTS
                               for m in group for d in deps[m])
                    emitted.append(sum(len(('import ' + d + '\n').encode()) for d in needs))
                cost = base - imports + sum(emitted) + len(order) * len('section\nend\n')
                print('bundle', label, cap, len(groups), imports, sum(emitted), cost,
                      base - cost, round(5.76 * (len(order) - len(groups)), 2))

                if cap == 20 and label == 'four':
                    frozen = ''.join(f'W{i:03}\t' + ' '.join(group) + '\n'
                                     for i, group in enumerate(groups))
                    assert hashlib.sha256(frozen.encode()).hexdigest() == (
                        'de5afe7718468d6440280763fea42531db5e17733a00855ca9300b0488194315')
                    if '--order' in sys.argv:
                        print(frozen, end='')
                    if '--bypass' in sys.argv:
                        # Same order and group identifiers as W22's SH/SR measurements.
                        raw = grouped = count = 0
                        for i, group in enumerate(groups):
                            keep = set(group) - skip
                            count += int(bool(keep))
                            needs = {owner_id.get(d, d) for m in keep for d in expanded(m)}
                            needs.discard(f'W{i:03}')
                            grouped += charge(needs)
                            raw += sum(charge(get(m)[1]) for m in keep)
                        raw += change
                        net = raw - grouped - 12 * len(core - skip)
                        print('after-bypass', count, raw, grouped, net, total(core-skip)+change-net)
                        kept = [[m for m in group if m not in skip] for group in groups]
                        if '--prune' in sys.argv:
                            combined_imports(folder / 'graph.tsv', kept, slots, expanded, charge)
                        if '--schedule' in sys.argv:
                            sweep(kept, expanded, slots, charge,
                                  Path(sys.argv[sys.argv.index('--schedule') + 1]), folder / 'graph.tsv')

        for m in four:
            visit(m)
        assert set(order) == core
        price('four')
        for m in sorted(roots):
            visit(m)
        assert set(order) == all_mods
        price('cited')

    if '--bundles' in sys.argv:
        bundles(Path(sys.argv[sys.argv.index('--bundles') + 1]))

    types = Counter()
    digest = hashlib.sha256()
    with subprocess.Popen(['git', 'cat-file', '--batch'], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as reader:
        for m in sorted(all_mods):
            role = 'owner' if m in owner else 'four' if m in core else 'extra'
            data = f'{role}\t{m}\t{files[m]}\t{get(m)[0]}'
            digest.update((data + '\n').encode())
            if '--manifest' in sys.argv:
                print(data)
            if m not in owner:
                continue
            reader.stdin.write((files[m] + '\n').encode())
            reader.stdin.flush()
            sha, kind, size = reader.stdout.readline().split()
            if kind != b'blob' or sha.decode() != files[m]:
                raise ValueError(m)
            src = reader.stdout.read(int(size)).decode()
            if reader.stdout.read(1) != b'\n':
                raise EOFError(m)
            # Text sensitivity only. This deliberately over-removes, without writing source.
            body = re.sub(r'/-.*?-/|--[^\n]*', '', src, flags=re.S)
            types['comment'] += len(src.encode()) - len(body.encode())
            role = 'other'
            for line in body.splitlines(keepends=True):
                if line.strip() and not line[0].isspace():
                    role = ('commands' if re.match(
                        r'(?:import|open|namespace|end|section|set_option|variable|attribute|'
                        r'noncomputable section|#print)\b', line) else 'other')
                if role == 'other' and ':= by' in line:
                    header, rest = line.split(':= by', 1)
                    types['other'] += len(header.encode())
                    line = ':= by' + rest
                    role = 'proof'
                types[role] += len(line.encode())
        reader.stdin.close()
    assert sum(types.values()) == total(owner)
    print('owner sensitivity', dict(types))
    print('manifest digest', digest.hexdigest())


def cuts(files, excluded, get, walk, redirects):
    """Sequential import substitutions. Keep all direct evidence and both security roots."""
    roots = census(files, excluded, get, walk, (ENTRY, *FLOOR, LOCAL), cuts=True)
    initial = set(roots)
    original, gaps = walk(roots)
    print('baseline', len(original), 'unresolved', len(gaps))
    current = original
    for title, old, new, callers, needed in [
        ('list', 'Uniform2752OwnerStops', 'Uniform2752CarryPath',
         {'SignDirectList2752'}, {'Alias29Refusal'}),
        ('calls', 'HT3LaunchImageCalls', 'HT3LaunchCallTrace',
         {'Uniform2752KeygenPrefix', 'SignLogA5TraceBound2752', 'SignLogHT3LeafPart2752'},
         {'HT3FirstEntry2752', 'HT3Descent2752'}),
        ('leaves', 'Uniform2752JoinLeafDet', 'Uniform2752JoinLeafBuild',
         {'Uniform2752JoinLeafFlags'}, set()),
    ]:
        actual = {m for m in current if old in get(m)[1]}
        if callers != actual:
            raise ValueError((old, sorted(actual)))
        for m in callers:
            redirects[m, old] = new
        roots.update(needed)
        kept, now = walk(roots)
        if now != gaps or kept - current or old in kept:
            raise ValueError((title, sorted(now ^ gaps), sorted(kept - current)))
        removed = current - kept
        gross = sum(get(m)[0] for m in removed)
        print(title, len(removed), 'gross', gross, 'net', gross - 4096)
        if '--paths' in sys.argv:
            for m in sorted(removed):
                print(title, m, files[m], get(m)[0], sep='\t')
        if title == 'leaves':
            check_leaf_clients(files, get, kept)
            if '--timings' in sys.argv:
                measurements(removed, files, Path(sys.argv[sys.argv.index('--timings') + 1]))
        current = kept
    if '--boundary' in sys.argv:
        boundary(files, get, roots, initial, redirects, Path(sys.argv[sys.argv.index('--boundary') + 1]))
    if '--spacing' in sys.argv:
        import runpy
        helper = Path(__file__).with_name('SignerSpacing2752.py')
        runpy.run_path(str(helper))['measure'](files, current, sys.argv[sys.argv.index('--spacing') + 1])


def inventory():
    table = csv.DictReader(io.StringIO(git('show', BASE + ':tables/EXCLUDED.csv')))
    excluded = {r['module']: int(r['bytes']) for r in table}
    files = sources(BASE)
    fallback = sources(WALK)
    cache = {}
    redirects = {}
    with subprocess.Popen(['git', 'cat-file', '--batch'], cwd=ROOT,
                          stdin=subprocess.PIPE, stdout=subprocess.PIPE) as reader:

        def get(name):
            if name not in cache:
                reader.stdin.write((files[name] + '\n').encode())
                reader.stdin.flush()
                sha, kind, length = reader.stdout.readline().split()
                if kind != b'blob' or sha.decode() != files[name]:
                    raise ValueError(name)
                n = int(length)
                data = reader.stdout.read(n)
                if len(data) != n or reader.stdout.read(1) != b'\n':
                    raise EOFError(name)
                cache[name] = n, header_imports(data.decode())
            return cache[name]

        def walk(roots):
            todo, seen, gaps = list(roots), set(), set()
            while todo:
                name = todo.pop()
                if name in seen or name.partition('.')[0] in EXTERNAL_ROOTS:
                    continue
                if name not in files:
                    gaps.add(name)
                    continue
                seen.add(name)
                todo.extend(redirects.get((name, dep), dep) for dep in get(name)[1])
            return seen, gaps

        def report(label, *roots):
            seen, gaps = walk(roots)
            tables = gaps & excluded.keys()
            missing = gaps - tables
            print(label, len(seen), sum(get(m)[0] for m in seen),
                  len(tables), sum(excluded[m] for m in tables), len(missing))
            return missing

        if sys.argv[1:2] == ['--cuts']:
            cuts(files, excluded, get, walk, redirects)
            reader.stdin.close()
            return
        if sys.argv[1:2] == ['--census']:
            extra = census(files, excluded, get, walk, (ENTRY, *FLOOR, LOCAL))
            if len(sys.argv) >= 3 and sys.argv[2] != '--paths' and '--ledger' not in sys.argv:
                measurements(extra, files, Path(sys.argv[2]))
            reader.stdin.close()
            return

        print('graph files bytes excluded historical_bytes unresolved')
        report('security', SECURITY)
        report('owner', ENTRY)
        report('floor', *FLOOR)
        report('local', LOCAL)
        roots = (ENTRY, *FLOOR, LOCAL)
        report('union', *roots)
        redirects['SignLogComplete2752', SECURITY] = 'Assembly2752Limits'
        report('split-completeness', *roots)
        redirects['ReaderOwnerIssue2752', 'Uniform2752MaskFirstFacts'] = 'Uniform2752MaskOwnerWitness'
        missing = report('split-both', *roots)
        print('unresolved:', *sorted(missing))
        added = set()
        while True:
            new = (missing & fallback.keys()) - excluded.keys() - files.keys()
            if not new:
                break
            files.update({m: fallback[m] for m in new})
            added.update(new)
            _, missing = walk(roots)
        print('from', WALK, *sorted(added))
        report('with-walk', *roots)
        report('with-security', *roots, SECURITY)
        if missing - excluded.keys():
            print('still unresolved:', *sorted(missing - excluded.keys()))
        if len(sys.argv) == 2:
            measurements(walk(roots)[0], files, Path(sys.argv[1]))
        reader.stdin.close()


if __name__ == '__main__':
    inventory()
