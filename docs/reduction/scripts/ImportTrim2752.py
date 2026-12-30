"""Suggest owner-based import cuts from build-queue artifacts. No Lean or source access."""
import argparse
from collections import Counter
import csv
from dataclasses import dataclass, field
from functools import lru_cache
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re
import sys

# Same external boundaries as the queue. Costs below are local object costs only.
EXTERNAL = {'Lean','Init','Std','Mathlib','Batteries','Aesop','Qq','Plausible',
            'ProofWidgets','ImportGraph','LeanSearchClient','ShrincsGolf','ShrincsGolfCandidate'}


@dataclass
class Record:
    size: int
    imports: tuple = ()
    uses: dict = field(default_factory=dict)
    special: bool = False
    problem: str = ''
    trace: str = ''


def decode(name, data, size):
    if data['version'] != 5 or data['module'] != name:
        raise ValueError('module or version mismatch')
    imports = []
    special = False
    for item in data['directImports']:
        dep, private, all_names, meta = item
        if not isinstance(dep,str) or not all(type(x) is bool for x in item[1:]):
            raise ValueError('import format')
        special |= private or all_names or meta
        imports.append(dep)
    uses = {}
    for key, info in data['references'].items():
        tag, = json.loads(key).items()
        kind, ident = tag
        if kind == 'f' or not info['usages']:
            continue
        if kind != 'c':
            raise ValueError('unknown reference')
        owner, decl = ident['m'], ident['n']
        if owner != name:
            uses.setdefault(owner, []).append(decl)
    return Record(size,tuple(dict.fromkeys(imports)),uses,special)


def read_manifest(path, cache):
    records = {}
    with path.open() as fp:
        for r in csv.DictReader(fp, delimiter='\t'):
            m, trace = r['module'], r['trace']
            if not re.fullmatch(r'[\w.\-]+',m) or m.startswith('.') or m in records:
                raise ValueError('invalid or duplicate module')
            if not re.fullmatch('[0-9a-f]{32}',trace):
                raise ValueError('invalid trace')
            stem = cache/m[:40]/(m+'.'+trace)
            size = 0
            try:
                size = Path(str(stem)+'.olean').stat().st_size
                record = decode(m,json.loads(Path(str(stem)+'.ilean').read_bytes()),size)
            except FileNotFoundError:
                record = Record(size,problem='missing-index' if size else 'missing-object')
            except (ValueError, KeyError, TypeError, AttributeError):
                record = Record(size,problem='invalid-index')
            record.trace = trace
            records[m] = record
    if not records:
        raise ValueError('empty manifest')
    return records


def history(paths, names):
    counts = Counter()
    for directory in sorted({p.resolve() for p in paths}):
        # The queue writes Module.log only for an actual invocation, including failures.
        manifest = directory/'MANIFEST.tsv'
        with manifest.open() as fp:
            started = {r['module'] for r in csv.DictReader(fp,delimiter='\t')
                       if r['state']=='build' and r['module'] in names}
        for path in directory.glob('*.log'):
            if path.stem in started:
                counts[path.stem] += 1
    return counts


def join(masks):
    out = 0
    for mask in masks:
        out |= mask
    return out


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits ^= bit


def analyze(records, roots=(), pin=(), reloads=None):
    names = set(records)
    roots, pin = set(roots), set(pin)
    unknown = (roots|pin)-names
    if unknown:
        raise ValueError('not in manifest: '+', '.join(sorted(unknown)))
    deps = {m: tuple(u for u in records[m].imports if u in names) for m in sorted(names)}
    order = list(TopologicalSorter(deps).static_order())
    bit = {m:1<<i for i,m in enumerate(order)}
    weights = [records[m].size for m in order]
    # One bit mask per binary place of the object sizes. Popcount evaluates
    # the weighted sum without iterating through a large closure per module.
    planes = [join(1<<i for i,w in enumerate(weights) if w>>k&1)
              for k in range(max(weights,default=0).bit_length())]

    @lru_cache(maxsize=4096)
    def cost(mask):
        return sum((mask & p).bit_count()<<k for k,p in enumerate(planes))

    def mods(mask):
        return sorted(order[i] for i in indices(mask))

    before, after, problems, extern, results = {}, {}, {}, {}, {}
    for m in order:
        r = records[m]
        old = deps[m]
        b = join(before[u] for u in old)
        before[m] = b | bit[m]
        bad = set().union(*(problems[u] for u in old))
        ext = set(r.imports)-names
        missing = {x for x in ext if x.split('.')[0] not in EXTERNAL}
        owners = set(r.uses) & names
        unreachable = owners-set(u for u in owners if b & bit[u])
        unresolved = {x for x in r.uses if x not in names and x.split('.')[0] not in EXTERNAL}
        if r.problem or missing or unreachable or unresolved:
            bad.add(m)
        problems[m] = bad
        extern[m] = ext.union(*(extern[u] for u in old))
        reason = (r.problem or ('unknown-dependency' if missing or unresolved or unreachable else '')
                  or ('incomplete-ancestor' if bad else '') or ('pinned' if m in pin else '')
                  or ('special-import' if r.special else '')
                  or ('no-local-uses' if old and not owners else ''))
        keep = set(old) if reason else set()
        need = owners | keep
        # Incomplete observations cannot license introducing an unreachable edge.
        if bad:
            need = set(old)
        required = join(bit[u] for u in need)
        below = join(after[u] ^ bit[u] for u in need)
        front = keep | {u for u in need if not (below & bit[u])}
        a = join(after[u] for u in front)
        if a != required | below or a & ~b:
            raise AssertionError(m)
        after[m] = a | bit[m]
        local = join(before[u] for u in front)
        lost_ext = extern[m]-ext-set().union(*(extern[u] for u in front))
        # Restore vanished external roots explicitly. These carry no project bytes.
        proposal = [u for u in r.imports if u in ext or u in front]
        proposal += sorted((front-set(old)) | lost_ext)
        observed = join(bit[u] for u in owners)
        unused = [u for u in old if not bad and not before[u] & observed]
        cut = [u for u in old if u not in front]
        runs = 1 if reloads is None else reloads.get(m,0)
        saved = cost(b ^ a)
        direct = cost(b ^ local)
        results[m] = dict(module=m,trace=r.trace,status=reason or 'review',
                          loads=runs,old_bytes=cost(b),new_bytes=cost(a),
                          removed_bytes=saved,score=saved*runs,local_bytes=direct,
                          local_score=direct*runs,imports=list(r.imports),minimal=proposal,
                          unused=unused,drop=cut,add=sorted(front-set(old)),
                          restore_external=sorted(lost_ext),owners=sorted(owners),
                          incomplete=sorted(bad)[:8],unknown=sorted(missing|unreachable|unresolved))
    selected = join(before[u] for u in roots) if roots else (1<<len(order))-1
    return sorted((results[m] for m in mods(selected)),key=lambda x:(-x['score'],-x['local_score'],x['module']))


def write_report(rows, dest):
    dest.mkdir()
    fields = list(rows[0])
    for name,order in [('ranked',rows),('standalone',sorted(rows,key=lambda r:(-r['local_score'],r['module'])))]:
        with (dest/(name+'.tsv')).open('x') as f:
            writer = csv.writer(f,delimiter='\t',lineterminator='\n')
            writer.writerow(fields)
            for row in order:
                writer.writerow([' '.join(row[k]) if isinstance(row[k],list) else row[k] for k in fields])
    with (dest/'proposals.jsonl').open('x') as f:
        for r in rows:
            print(json.dumps(r,sort_keys=True,ensure_ascii=False),file=f)
    print('modules',len(rows),'changes',sum(r['imports']!=r['minimal'] for r in rows),
          'incomplete',sum(bool(r['incomplete']) for r in rows))
    print('mapped bytes times loads',sum(r['old_bytes']*r['loads'] for r in rows),
          'projected removal',sum(r['score'] for r in rows))


def fixture():
    # The two branches share A. D uses L and R's ancestor A, but only R
    # currently passes A through after L drops it. Restore A explicitly at D.
    def rec(size,im='',uses=''):
        return Record(size,tuple(im.split()),{m:['x'] for m in uses.split()})
    data = {'A':rec(3,'Mathlib'), 'B':rec(7), 'L':rec(11,'A B','B'),
            'R':rec(13,'A','A'), 'D':rec(17,'L R','A L'), 'E':rec(19,'D','D'),
            'F':rec(23,'L R','A'), 'G':rec(29,'L R','R A'),
            'H':rec(31,'R A','R A'), 'I':rec(37,'L R')}
    rows = analyze(data,reloads=Counter(D=3,E=7,F=2,G=1))
    by = {r['module']:r for r in rows}
    assert by['L']['restore_external']==['Mathlib']
    assert by['D']['minimal']==['L','A'] and by['D']['score']==39
    assert by['E']['local_score']==0 and by['E']['score']==91
    assert by['F']['minimal']==['A'] and by['F']['removed_bytes']==31
    assert by['G']['minimal']==['R'] and by['G']['removed_bytes']==18
    assert by['H']['minimal']==['R'] and by['H']['removed_bytes']==0
    assert by['I']['drop']==[] and by['I']['unused']==['L','R']
    assert rows[0]['module']=='E'
    assert len(analyze(data,['D']))==5
    assert not any(r['drop'] for r in analyze(data,['D'],['L','D']))
    bad = analyze(dict(data,A=Record(3,problem='missing-index')))
    assert not any(r['drop'] for r in bad)
    doc = dict(version=5,module='L',directImports=[['A',False,False,False],['B',False,False,False]],
               references={json.dumps({'c':{'m':m,'n':'x'}}):{'usages':u}
                           for m,u in [('B',[[0,1,2,3]]),('A',[]),('L',[[0,0,1,1]])]})
    assert decode('L',doc,11)==data['L']
    print('diamond: 10 modules, 91 byte-loads at E, 39 at D, 62 at F')
    # Exhaust every four-vertex ordered DAG, assigning each possible edge
    # one of absent, unused or used. Compare against an independent set walk.
    from itertools import product
    nodes = 'ABCD'
    edges = [(m,u) for m in nodes for u in nodes if u<m]
    for code in product(range(3),repeat=len(edges)):
        graph = {}
        closure = {}
        for m in nodes:
            im = [u for (v,u),k in zip(edges,code) if v==m and k]
            uses = [u for (v,u),k in zip(edges,code) if v==m and k==2]
            graph[m] = rec(1,' '.join(im),' '.join(uses))
            closure[m] = {m}.union(*(closure[u] for u in uses or im))
        for row in analyze(graph):
            m = row['module']
            assert row['new_bytes']==len(closure[m])-1
            assert closure[m]=={m}.union(*(closure[u] for u in row['minimal']))
            if graph[m].uses:
                for dep in row['minimal']:
                    assert dep not in set().union(*(closure[u] for u in row['minimal'] if u!=dep))
    print('729 ordered graphs: closure, reachability and frontier checks passed')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--manifest',type=Path)
    p.add_argument('--cache',type=Path)
    p.add_argument('--out',type=Path)
    p.add_argument('--root',action='append',default=[])
    p.add_argument('--pin',action='append',default=[])
    p.add_argument('--history',type=Path,nargs='+',metavar='JOB_DIR')
    p.add_argument('--self-test',action='store_true')
    args = p.parse_args()
    if args.self_test:
        fixture()
        return
    if not (args.manifest and args.cache and args.out):
        p.error('supply --manifest, --cache and --out or use --self-test')
    records = read_manifest(args.manifest,args.cache)
    runs = history(args.history,records) if args.history else None
    write_report(analyze(records,args.root,args.pin,runs),args.out)


if __name__=='__main__':
    main()
