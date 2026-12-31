"""Cross-check signer and Walk additions. Graph edits from WalkUnion2752 at 6ecad79b0."""
from functools import lru_cache
from pathlib import Path
import csv
import hashlib
import re
import subprocess
import sys

main = '339386afd172a8757d2d44c12a1465f0d8a734ff'
source = '275c88ebb605329223b4c80f3c66d8c7bc2da1bd'
p = 'Uniform2754ChainRadiusProofJoint'
shift = p+'Shift'
warm = 'Uniform2754ChainWarmProof'
core = ['SecurityBands2752', 'SecurityClose2752']
roots = core + ['SourceFinalCheck2752']


def index(ref):
    return {line.split()[3][4:-5].replace('/','.'):  line.split()[2] for line in
            subprocess.check_output(['git','ls-tree','-r',ref,'src/']).decode().splitlines()
            if line.endswith('.lean')}


def run(folder, reader):
    def ledger(filename,digest):
        path = folder / filename
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
        return list(csv.reader(path.read_text().splitlines(),delimiter='\t'))

    fixed = {m:d.split() for m,d in ledger('graph.tsv',
        'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc')}
    sys.path.insert(0, str(Path(__file__).resolve().parents[3]/'tools'))
    from build import header_imports, EXTERNAL_ROOTS
    objects = index(source) | index(main)
    raw = {}

    @lru_cache(None)
    def deps(m):
        if m in fixed:
            return fixed[m]
        if m not in objects:
            return []
        reader.stdin.write((objects[m]+'\n').encode())
        reader.stdin.flush()
        data = reader.stdout.read(int(reader.stdout.readline().split()[2]))
        assert reader.stdout.read(1)==b'\n'
        raw[m] = len(data)
        return [d for d in header_imports(data.decode()) if d.partition('.')[0] not in EXTERNAL_ROOTS]

    small = '--small' in sys.argv
    def small_edges(m, edges):
        if small and m == 'Uniform2754LightLargeTickets':
            return ['Uniform2754LightJoinedSplit']
        if small and m == 'SourceWalkGrid2752':
            return edges[:3]
        return edges

    def close(start, flags):
        work = list(start)
        found = set()
        while work:
            m = work.pop()
            if m in found:
                continue
            found.add(m)
            d = deps(m)
            if 'C' in flags:
                if m == 'Uniform2752LocalFourNatural':
                    d = [shift+'Deck','Uniform2754ChainBandsPosted'] + d[1:]
                if m == warm+'TraceTotal':
                    d = [warm+'FourPrice',warm+'TraceReduction']
            if 'O' in flags and m.startswith(p):
                edit = {'OwnerLift22':'Owner22 Upper Bulk','Bulk':'Sparse',
                        'Owner22':'HotPaid','HotPaid':'HotSpan','HotSpan':'Sparse',
                        'OwnerLedger':'OwnerUnmuted OwnerBookMenu','OwnerMerge22':'OwnerFamily'}
                if 'K' not in flags:
                    edit['LaneCore'] = 'Sparse'
                if m[len(p):] in edit:
                    d = [p+x for x in edit[m[len(p):]].split()]
                if m == p+'Monotone':
                    d = [x for x in d if x!=p+'Receipt22']
            if 'P' in flags and m in {shift+'ModeKernel',shift+'BroadKernel'}:
                d = [x for x in d if x!='Uniform2754ChainPrefixProofCell']
            if 'F' in flags and m == shift+'LightJoined':
                d = d[:2]+['Uniform2752WalkGuardGrid']
            work.extend(small_edges(m,d) if flags else d)
        return found



    assert close(core,'') == fixed.keys()
    base = close(core,'COPF')
    both = close(roots,'COPF')
    extra = both-fixed.keys()
    missing = extra-raw.keys()
    reentered = (both-base)&fixed.keys()
    assert (len(extra),len(missing),len(reentered)) == ((594,4,48) if small else (776,10,86))
    excluded = subprocess.check_output(['git','show',main+':tables/EXCLUDED.csv'],text=True)
    prices = {r['module']:int(r['bytes']) for r in csv.DictReader(excluded.splitlines())}
    estimated = sum(prices[m] for m in missing)
    measured = sum(raw[m] for m in extra-missing)
    assert (estimated,measured)==((121718,1960785) if small else (179999,2620229))
    signer = runpy.run_path(str(Path(__file__).with_name('OwnerBundles2752.py')))
    inventory = {line.decode().split()[1] for line in signer['data']['lines']}
    assert len(inventory)==2430 and not inventory.intersection(extra)
    for removed in [set(),signer['skip']]:
        boundary = {d for m in signer['deps'] if m not in removed
                    for first in signer['deps'][m]
                    for d in (signer['frontier'](first) if removed else {first})
                    if d in fixed}
        assert len(boundary)==213 and boundary <= both
        assert close(boundary,'COPF') <= both
    for label,names in [('Walk',extra),('reentered',reentered),('boundary',boundary)]:
        digest = hashlib.sha256(''.join(m+'\n' for m in sorted(names)).encode()).hexdigest()
        print(label,len(names),digest)
    assert not (base-fixed.keys())
    other = extra
    # Keep the original per-file body. Share only complete matching scope prefixes.
    omitted = {warm+'Trace'+x for x in ['Total','Final','EndTotal','Limited']}
    omitted |= {shift+x for x in ('Warm','Invoice','Joined','EventScope','Compressed',
               'ReplayTotal','SlicedTotal','Whole','Forecast','LightJoined')}
    loaded = {}
    heads = {}
    tail = {}
    for m in sorted(other):
        if m not in raw:
            loaded[m] = ''
        else:
            reader.stdin.write((objects[m]+'\n').encode())
            reader.stdin.flush()
            data = reader.stdout.read(int(reader.stdout.readline().split()[2]))
            assert reader.stdout.read(1)==b'\n'
            loaded[m] = data.decode()
        heads[m],tail[m] = (),0
        if m in omitted or re.fullmatch(warm+'TraceSlice(16B1|32B1|64B1|16B7)Q[0-9]+',m):
            continue
        lines = [l for l in loaded[m].splitlines() if l.strip() and not l.startswith('import ')]
        header,ends = [],[]
        for line in lines:
            if line.startswith('namespace '):
                ends.append('end '+line[10:])
            elif line in ('noncomputable section','section'):
                ends.append('end')
            elif not line.startswith(('open ','set_option ','local notation ')):
                break
            header.append(line)
        if ends and lines[-len(ends):]==ends[::-1]:
            heads[m] = tuple(header)
            tail[m] = sum(len(l.encode())+1 for l in ends)
    # Rebuild outgoing edges for the only changed supplier files.
    needs = {}
    for m in other:
        ds = small_edges(m,deps(m))
        if m==shift+'LightJoined':
            ds = ds[:2]+['Uniform2752WalkGuardGrid']
        if m in (shift+'ModeKernel',shift+'BroadKernel'):
            ds = [x for x in ds if x!='Uniform2754ChainPrefixProofCell']
        needs[m] = set(ds)&other
    schedule = []
    left = set(other)
    done = set()
    while left:
        group = []
        cost = checks = 0
        while len(group)<8:
            candidates = [m for m in left if needs[m]<=done and
                          (not group or (heads[m] and heads[m]==heads[group[0]]
                           and cost+raw.get(m,0)<=65536 and checks+loaded[m].count('decide +kernel')<=64))]
            if not candidates:
                break
            m = min(candidates)
            group.append(m)
            left.remove(m)
            done.add(m)
            cost += raw.get(m,0)
            checks += loaded[m].count('decide +kernel')
        assert group
        schedule.append(group)

    fingerprint = hashlib.sha256(''.join(' '.join(g)+'\n' for g in schedule).encode()).hexdigest()
    print(fingerprint,len(schedule))
    assert fingerprint == ('8e2668e51f8f031393fcff35e16d0e48c53e070a79aa5caf14559ca29319cde0'
                           if small else '0b241fbafe38aa3e1c8fd6d08a4585741a354becb4814dc67eecdbd2f75a6dd2')
    weight = {m:raw[m] if m in raw else prices[m] for m in extra}
    for count in (7,8,10,12):
        packs = [sum(schedule[i:i+count],[]) for i in range(0,len(schedule),count)]
        rank = {m:j for j,m in enumerate(sum(packs,[]))}
        assert rank.keys()==extra
        assert all(rank[d]<rank[m] for m in extra for d in needs[m])
        owner = dict(signer['slots'])
        owner.update({m:f'R{i:03}' for i,g in enumerate(packs) for m in g})
        before = after = 0
        for i,g in enumerate(packs):
            req = set()
            for m in g:
                ds = header_imports(loaded[m])
                before += signer['cost'](ds)
                req.update(ds)
                req.update(small_edges(m, ds))
                if m == shift+'LightJoined':
                    req.add('Uniform2752WalkGuardGrid')
            targets = {owner.get(d,d) for d in req}-{f'R{i:03}'}
            after += signer['cost'](targets)
        if small and count == 10:
            assert (before,after,len(packs)) == (46419,5156,53)
        print('imports',before,after,'net',before-after-12*len(other))
        size = max(sum(weight[m] for m in g) for g in packs)
        print('grouping',count,len(packs),780+117+len(packs),size,max(map(len,packs)))
    reader.stdin.close()


if __name__ == '__main__':
    import runpy
    assert __debug__
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
        run(Path(sys.argv[3]),proc)
