"""Replay CW and OW projections from the frozen S billing manifests."""
import csv
import hashlib
from pathlib import Path
import sys


def run(folder, launch=None):
    def rows(name, digest):
        source = folder / name
        assert hashlib.sha256(source.read_bytes()).hexdigest() == digest
        return list(csv.reader(source.read_text().splitlines(), delimiter='\t'))

    graph = dict((m, deps.split()) for m, deps in rows('graph.tsv',
        'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc'))
    sizes = {m: int(n) for m, n, _ in rows('sizes.tsv',
        '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13')[1:]}
    cpu = {m: max(0, round(100 * float(t)) - 576) for m, _, _, t, *_ in
           rows('rest8847.tsv',
                'e3fe11f18badec5ad3e9c09d2a749ad83dfd2b16a2a24786014f67636a038dce')[1:]
           if t != '-'}
    roots = {'SecurityClose2752', 'SecurityBands2752'}

    def closure(edges, extra=()):
        work = list(roots.union(extra))
        seen = set()
        while work:
            m = work.pop()
            if m not in seen:
                seen.add(m)
                work.extend(edges[m])
        return seen

    base = closure(graph)
    assert base == sizes.keys()

    def report(label, cut):
        digest = hashlib.sha256(''.join(m+'\n' for m in sorted(cut)).encode()).hexdigest()
        print(label, len(cut), sum(sizes[m] for m in cut),
              sum(cpu[m] for m in cut & cpu.keys()) / 100, len(cut - cpu.keys()), digest)
        if launch:
            with launch.open() as stream:
                print('whole bundles', sum(set(r['members'].split()) <= cut
                      for r in csv.DictReader(stream, delimiter='\t')))

    p = 'Uniform2754ChainRadiusProofJoint'
    warm = graph.copy()
    warm['Uniform2752LocalFourNatural'] = [p+'ShiftDeck', 'Uniform2754ChainBandsPosted',
        'Uniform2752LocalFourRetained', 'Uniform2752LocalFourJoint']
    cw = base - closure(warm)
    report('CW', cw)
    owner = graph.copy()
    for name, deps in [('OwnerLift22', 'Owner22 Upper Bulk'), ('Bulk', 'Sparse'),
                       ('Owner22', 'HotPaid'), ('HotPaid', 'HotSpan'), ('HotSpan', 'Sparse'),
                       ('OwnerLedger', 'OwnerUnmuted OwnerBookMenu'),
                       ('OwnerMerge22', 'OwnerFamily')]:
        owner[p+name] = [p+d for d in deps.split()]
    owner[p+'Monotone'] = [d for d in graph[p+'Monotone'] if d != p+'Receipt22']
    cut = base - closure(owner)
    assert not cw & cut
    report('OW gross', cut)
    helpers = {m for m in cut if not m.startswith(p)}
    report('OW', base - closure(owner, helpers))
    slim = owner.copy()
    slim[p+'LaneCore'] = [p+'Sparse']
    report('OW slim', base - closure(slim, helpers | {p+'LaneCore'}))
    report('CW2', base - closure(warm, {'Uniform2754ChainWarmProofBulk'+s
                                        for s in ('Cell', 'Fronts', 'Rears')}))
    report('OW LaneCore', base - closure(owner, helpers | {p+'LaneCore'}))


if __name__ == '__main__':
    run(*map(Path, sys.argv[1:]))
