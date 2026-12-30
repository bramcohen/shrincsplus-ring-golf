"""Suggest import cuts from queue artifacts or Git sources, without running Lean."""
import argparse
from collections import Counter
import csv
from dataclasses import dataclass, field
from functools import lru_cache
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re

# Same external boundaries as the queue. Costs below are local object costs only.
EXTERNAL = {'VCVio','RiscvZkvm','Lean','Init','Std','Mathlib','Batteries','Aesop','Qq','Plausible',
            'ProofWidgets','ImportGraph','LeanSearchClient','ShrincsGolf','ShrincsGolfCandidate'}


@dataclass
class Record:
    size: int
    imports: tuple = ()
    uses: dict = field(default_factory=dict)
    special: bool = False
    problem: str = ''
    aggregator: bool = False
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


def analyze(records, roots=(), pin=(), reloads=None, review=0):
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

    demands = {}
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
                  or ('aggregator' if r.aggregator else '')
                  or ('special-import' if r.special else '')
                  or ('no-local-uses' if old and not owners else ''))
        keep = set(old) if reason else set()
        need = owners | keep
        # Incomplete observations cannot license introducing an unreachable edge.
        if bad:
            need = set(old)
        required = join(bit[u] for u in need)
        demands[m] = required
        below = join(after[u] ^ bit[u] for u in need)
        front = keep | {u for u in need if not (below & bit[u])}
        a = join(after[u] for u in front)
        if a != required | below or a & ~b:
            raise AssertionError(m)
        after[m] = a | bit[m]
        old_below = join(before[u] ^ bit[u] for u in need)
        solo = keep | {u for u in need if not (old_below & bit[u])}
        local = join(before[u] for u in solo)
        if local != join(before[u] for u in front):
            raise AssertionError('standalone mismatch: '+m)
        standalone = [u for u in r.imports if u in ext or u in solo]
        standalone += sorted((solo-set(old)) | (extern[m]-ext-set().union(*(extern[u] for u in solo))))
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
                          restore_external=sorted(lost_ext),owner_count=len(owners),
                          standalone=standalone,local_drop=[u for u in old if u not in solo],
                          local_add=[u for u in standalone if u not in r.imports],
                          objects=mods(b ^ local),
                          incomplete=sorted(bad)[:8],unknown=sorted(missing|unreachable|unresolved))
    selected = join(before[u] for u in roots) if roots else (1<<len(order))-1
    rows = sorted((results[m] for m in mods(selected)),key=lambda x:(-x['score'],-x['local_score'],x['module']))


    if review:
        review_edits(rows,review,order,records,deps,before,bit,extern,demands,cost,mods)
        joint_deletions(rows,order,records,deps,before,bit,extern,demands,cost,mods)
    return rows


def review_edits(rows, limit, order, records, deps, before, bit, extern, demands, cost, mods):
    """Evaluate isolated header changes, propagating loss across every surviving path."""
    import heapq
    pos = {m:i for i,m in enumerate(order)}
    children = {m:[] for m in order}
    selected = {r['module'] for r in rows}
    for m in selected:
        for u in deps[m]:
            children[u].append(pos[m])
    candidates = sorted((r for r in rows if r['local_bytes'] and r['status']=='review'),
                        key=lambda r:(-r['local_score'],r['module']))
    for row in candidates[:limit]:
        m = row['module']
        losses = {m:before[m]^bit[m]}
        need = demands[m]
        blocked = {}
        local_removed = join(bit[x] for x in row['objects'])
        pending = children[m].copy()
        heapq.heapify(pending)
        seen = set(pending)
        while pending:
            v = order[heapq.heappop(pending)]
            lost = join(losses.get(i,0) for i in deps[v])
            for u in deps[v]:
                lost &= ~(before[u]^losses.get(u,0))
                if not lost:
                    break
            if not lost:
                continue
            losses[v] = lost
            req = lost & demands[v]
            need |= req
            if req & local_removed:
                blocked[v] = req & local_removed
            for i in children[v]:
                if i not in seen:
                    seen.add(i)
                    heapq.heappush(pending,i)
        below = join(before[order[i]] ^ (1<<i) for i in indices(need))
        front = set(mods(need & ~below))
        old = deps[m]
        ext = set(records[m].imports)-set(old)
        restore = extern[m]-ext-set().union(*(extern[x] for x in front))
        header = [u for u in records[m].imports if u in ext or u in front]
        header += sorted((front-set(old)) | restore)
        keep = set(old)
        for u in sorted(old,key=lambda u:(-cost(before[u]),u)):
            others = keep-{u}
            if need & ~join(before[x] for x in others):
                continue
            if extern[m]-ext-set().union(*(extern[x] for x in others)):
                continue
            keep.remove(u)
        row.update(blocked_count=len(blocked),blocked_examples=sorted(blocked)[:5],
                   downstream=header,delete=[u for u in old if u not in keep])
        for label, retained in [('safe',front),('delete',keep)]:
            covered = join(before[u] for u in retained)
            removed = losses[m] & ~covered
            if need & ~covered or removed & ~local_removed:
                raise AssertionError(m)
            impact = Counter(lost & removed for lost in losses.values())
            row[label+'_bytes'] = cost(removed)
            row[label+'_score'] = cost(removed)*row['loads']
            row[label+'_objects'] = mods(removed)
            row[label+'_affected'] = len(losses)-impact[0]
            row[label+'_once'] = sum(cost(bits)*count for bits,count in impact.items())


def joint_deletions(rows, order, records, deps, before, bit, extern, demands, cost, mods):
    """Accept whole deletion groups greedily while preserving every route demand."""
    by_name = {r['module']:r for r in rows}
    route = [m for m in order if m in by_name]
    current = {m:deps[m] for m in route}
    accepted = before
    for r in rows:
        r.update(joint_delete=[],joint_conflict='',joint_bytes=0,joint_loads_avoided=0,
                 object_bytes=records[r['module']].size)
    groups = [r for r in rows if r.get('delete_once',0)>0]
    for r in sorted(groups,key=lambda r:(-r['delete_once'],r['module'])):
        m = r['module']
        old = current[m]
        current[m] = tuple(u for u in old if u not in r['delete'])
        # Only m changed. If the new header still covers all old external
        # dependencies, every parent inherits the same external set as before.
        direct = set(records[m].imports)-set(old)
        if extern[m] != direct.union(*(extern[u] for u in current[m])):
            raise AssertionError('lost external dependency: '+m)
        trial = {}
        for v in route:
            scope = join(trial[u] for u in current[v])
            if demands[v] & ~scope:
                r['joint_conflict'] = v
                current[m] = old
                break
            trial[v] = scope | bit[v]
        else:
            accepted = trial
            r['joint_delete'] = r['delete']
    counts = Counter()
    for m in route:
        delta = before[m] ^ accepted[m]
        by_name[m]['joint_bytes'] = cost(delta)
        counts[delta] += 1
    for mask,n in counts.items():
        for u in mods(mask):
            by_name[u]['joint_loads_avoided'] += n
    if sum(r['joint_bytes'] for r in rows) != sum(
            r['joint_loads_avoided']*r['object_bytes'] for r in rows):
        raise AssertionError('inconsistent load counts')


def joint_tables(rows, dest):
    with (dest/'joint.tsv').open('x') as out:
        w = csv.writer(out,delimiter='\t',lineterminator='\n')
        w.writerow(['module','delete','conflict','isolated_bytes','accepted_delete'])
        for r in sorted(rows,key=lambda r:(-r['delete_once'],r['module'])):
            if r['delete_once']:
                w.writerow([r['module'],' '.join(r['delete']),r['joint_conflict'],
                            r['delete_once'],' '.join(r['joint_delete'])])


def review_table(rows, path):
    fields = ['module','trace','loads','local_bytes','blocked_count','blocked_examples',
              'downstream','safe_bytes','safe_score','safe_affected','safe_once','safe_objects',
              'delete','delete_bytes','delete_score','delete_affected','delete_once','delete_objects']
    with path.open('x') as out:
        w = csv.writer(out,delimiter='\t',lineterminator='\n')
        w.writerow(fields)
        for r in sorted(rows,key=lambda r:(-r['safe_score'],r['module'])):
            w.writerow([' '.join(r[k]) if isinstance(r[k],list) else r[k] for k in fields])


def write_report(rows, dest):
    dest.mkdir()
    reviewed = [r for r in rows if 'safe_score' in r]
    if reviewed:
        review_table(reviewed,dest/'downstream.tsv')
        joint_tables(reviewed,dest)
        with (dest/'joint_prices.tsv').open('x') as out:
            w = csv.writer(out,delimiter='\t',lineterminator='\n')
            w.writerow(['module','loads_avoided','object_bytes','aggregate_bytes'])
            for r in sorted(rows,key=lambda r:(-r['joint_loads_avoided']*r['object_bytes'],r['module'])):
                n = r['joint_loads_avoided']
                if n:
                    w.writerow([r['module'],n,r['object_bytes'],n*r['object_bytes']])
    fields = [k for k in rows[0] if all(k in r for r in rows)]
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
    print('weighted bytes',sum(r['old_bytes']*r['loads'] for r in rows),
          'projected removal',sum(r['score'] for r in rows))


def verify_losses():
    from random import Random
    rng=Random(235)
    n=0
    for k in range(150):
        g={}
        base={}
        for i in range(16):
            im=tuple(x for x in g if rng.randrange(3)==0)
            a=set().union(*(base[x] for x in im))
            v=str(i)
            g[v]=Record(i+1,im,dict.fromkeys(x for x in sorted(a) if rng.randrange(4)==0))
            base[v]=a|{v}
        rows = analyze(g,review=1000)
        cuts = {r['module']:set(r['joint_delete']) for r in rows}
        def joint_check(extra=None):
            reach = {}
            for m,r in g.items():
                removed = cuts[m] if not extra or m!=extra['module'] else set(extra['delete'])
                reach[m] = {m}.union(*(reach[u] for u in r.imports if u not in removed))
                if set(r.uses)-reach[m]:
                    return None
            return Counter(u for m in g for u in base[m]-reach[m])
        counts = joint_check()
        assert counts is not None
        for row in rows:
            assert counts[row['module']]==row['joint_loads_avoided']
            if row['joint_conflict']:
                assert joint_check(row) is None
            if 'downstream' not in row: continue
            n+=1
            a=row['module']
            def check(im):
                new={}
                blocked=set()
                for v in g:
                    new[v]={v}.union(*(new[u] for u in (im if v==a else g[v].imports)))
                    if set(g[v].uses)-new[v]:blocked.add(v)
                return blocked,sum(len(base[v]-new[v])>0 for v in g),sum(g[u].size for v in g for u in base[v]-new[v])
            assert len(check(row['standalone'])[0])==row['blocked_count']
            for label,im in [('safe',row['downstream']),('delete',set(g[a].imports)-set(row['delete']))]:
                assert check(im)==(set(),row[label+'_affected'],row[label+'_once'])
                for v in im:assert check(set(im)-{v})[0]
    assert n > 1000


def fixture():
    verify_losses()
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
    assert by['D']['standalone']==['L']
    text = ('/- example /- nested -/ import Dummy -/\nimport A B\n-- import C\n'
            'theorem N.proof : True := by trivial\n#check "falsePositive"')
    im, defs, refs, special, effect = scan_text(text)
    assert im==('A','B') and defs=={'proof'} and 'falsePositive' not in refs
    assert not special and not effect
    empty = {'A':rec(2),'B':rec(1),'C':rec(3,'A B')}
    lexical(empty, dict(A={'a'},B={'b'},C=set()),dict.fromkeys(empty,set()),{'A'}, {})
    assert next(row for row in analyze(empty) if row['module']=='C')['minimal']==['A','B']
    mini = {'A':rec(1),'B':rec(2,'A'),'C':rec(4,'A'),'D':rec(8,'B C')}
    counts, _ = lexical(mini,dict(A={'x'},B={'y'},C={'y'},D=set()),
                        dict(A=set(),B={'x'},C={'x'},D={'y'}),set(),{})
    assert counts=={'A':3,'B':1,'C':1,'D':0} and set(mini['D'].uses)=={'B','C'}
    # D uses A via two arms that both cross X. E imports A separately.
    graph = {'A':rec(3),'B':rec(5),'X':rec(7,'A B','B'),'L':rec(11,'X','X'),
             'R':rec(13,'X','X'),'D':rec(17,'L R','L R A'),'E':rec(19,'D A','D A')}
    def xrow():
        return next(r for r in analyze(graph,review=20) if r['module']=='X')
    x = xrow()
    assert x['blocked_examples']==['D'] and x['safe_bytes']==0 and x['delete']==[]
    graph['D'] = rec(17,'L R','L R')
    x = xrow()
    assert x['safe_objects']==['A'] and x['delete']==['A']
    assert x['delete_affected']==4 and x['safe_once']==12
    graph = {'A':rec(3,'',''),'B':rec(7,'',''),'L':rec(11,'A B','B'),
             'R':rec(13,'A B','B'),'D':rec(17,'L R','L R A')}
    together = {r['module']:r for r in analyze(graph,review=20)}
    assert together['L']['joint_delete']==['A'] and together['R']['joint_conflict']=='D'
    assert together['A']['joint_loads_avoided']==1 and together['L']['joint_bytes']==3
    for arm in ['L','R']:
        assert audit_batch(graph,{arm:('B',)})==[('A',1,3,3)]
    try:
        audit_batch(graph,{'L':('B',),'R':('B',)})
    except ValueError as exc:
        assert str(exc)=='D loses A'
    else:
        raise AssertionError('lost both paths to A')
    print('729 ordered graphs: closure, reachability and frontier checks passed')


# Pure source inventory. No Lean commands or compiler calls.
def clean(text):
    out = []
    pos = depth = 0
    scan = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
    nested = re.compile(r'/-|-/')
    while match := (nested if depth else scan).search(text,pos):
        if not depth:
            out.append(text[pos:match.start()])
        tok = match.group()
        if tok == '/-':
            depth += 1
        elif depth and tok == '-/':
            depth -= 1
        if not depth:
            out.append(' ')
        pos = match.end()
    if depth:
        raise ValueError('unterminated comment')
    return ''.join(out)+text[pos:]


IDENT = r"(?:[^\W\d]|_)[\w'!?₀-₉]*"
HEADER = re.compile(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)')
DECL = re.compile(r'\b(?:def|abbrev|theorem|lemma|structure|class|inductive|instance|opaque|axiom|alias)\s+('
                  +IDENT+r'(?:\.'+IDENT+r')*)')
EFFECT = re.compile(r'\b(?:instance|syntax|notation|infix[rl]?|prefix|postfix|macro_rules|macro|elab|export|attribute|initialize|deriving)\b|@\[')
WORDS = re.compile(IDENT)


def scan_text(text):
    body = clean(text)
    deps = []
    special = False
    lines = body.splitlines()
    start = len(lines)
    for i,line in enumerate(lines):
        line = line.strip()
        if not line or line in ('module','prelude'):
            special |= bool(line)
            continue
        m = HEADER.fullmatch(line)
        if not m:
            start = i
            break
        special |= not line.startswith('import ') or line.startswith('import all ')
        deps.extend(m[1].replace('«','').replace('»','').split())
    body = '\n'.join(lines[start:])
    defs = {s.split('.')[-1] for s in DECL.findall(body)}
    # Include fields and constructors for projection and dot notation.
    if re.search(r'\b(?:structure|class|inductive)\b',body):
        defs.update(re.findall(r'(?m)^[ \t]+(?:\|[ \t]*)?('+IDENT+r')[ \t]*(?::|\(|$)',body))
    words = set(WORDS.findall(body))
    return tuple(dict.fromkeys(deps)),defs,words,special,bool(EFFECT.search(body))


def source_graph(revision, roots, base=None):
    import io
    import subprocess
    import tomllib

    def git(*args):
        return subprocess.check_output(['git',*args])

    rev = git('rev-parse','--verify','--end-of-options',revision+'^{commit}').decode().strip()
    blobs = {}
    for entry in git('ls-tree','-r','-z',rev,'--','src').split(b'\0'):
        if entry.endswith(b'.lean'):
            info,path = entry.decode().split('\t',1)
            blobs[path[4:-5].replace('/','.')] = info.split()[2]
    config = tomllib.loads(git('show',rev+':lakefile.toml').decode())
    globs = {x for lib in config['lean_lib'] for x in lib.get('globs',[])}
    prefixes = tuple(x[:-1] for x in globs if x.endswith('*'))
    modules = {m for m in blobs if m in globs or m.startswith(prefixes)}
    excluded = {r['module']:int(r['bytes']) for r in csv.DictReader(
        io.StringIO(git('show',rev+':tables/EXCLUDED.csv').decode()))}
    todo = set(roots)
    if base:
        prior = git('rev-parse','--verify','--end-of-options',base+'^{commit}').decode().strip()
        changed = git('diff','--name-only',prior+'...'+rev,'--','src').decode().splitlines()
        changed = sorted(f[4:-5].replace('/','.') for f in changed if f.endswith('.lean'))
    else:
        changed = []
    notes = {}
    records,decls,words,effects = {},{}, {},set()
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        def read(m):
            cat.stdin.write((blobs[m]+'\n').encode())
            cat.stdin.flush()
            header = cat.stdout.readline().split()
            data = cat.stdout.read(int(header[2]))
            if cat.stdout.read(1)!=b'\n':
                raise ValueError('short git read')
            return data
        for m in changed:
            if m in modules and (m.startswith('SignLog') or re.search(
                    r'\bSignerLog\.sub\b|open SignerLog\s*\([^)]*\bsub\b',clean(read(m).decode()))):
                todo.add(m)
        if not todo or todo-modules:
            raise ValueError('missing roots in library: '+str(sorted(todo-modules)))
        selected = sorted(todo)
        queue = list(selected)
        while queue:
            m = queue.pop()
            if m in records:
                continue
            if m not in modules:
                records[m] = Record(excluded.get(m,0),special=True)
                decls[m], words[m] = set(),set()
                effects.add(m)
                notes[m] = 'excluded' if m in excluded else 'unlisted'
                continue
            data = read(m)
            im,defs,refs,special,risk = scan_text(data.decode())
            records[m] = Record(len(data),im,special=special,trace=blobs[m])
            decls[m],words[m] = defs,refs
            if risk:
                effects.add(m)
            queue.extend(u for u in im if u in modules or u.split('.')[0] not in EXTERNAL)
        cat.stdin.close()
    return records,decls,words,effects,notes,selected,rev


def lexical(records, decls, words, effects, notes):
    deps = {m:[u for u in records[m].imports if u in records] for m in sorted(records)}
    order = list(TopologicalSorter(deps).static_order())
    bits = {m:1<<i for i,m in enumerate(order)}
    protected = join(bits[m] for m in effects)
    opaque = join(bits[m] for m in notes)
    exports, up, down = {}, {}, dict.fromkeys(order,0)
    for m in order:
        for name in decls[m]:
            exports[name] = exports.get(name,0)|bits[m]
    annotations = {}
    for m in order:
        scope = join(up[u] for u in deps[m])
        up[m] = scope | bits[m]
        lexical_owners = scope & join(exports.get(x,0) for x in words[m])
        fixed = scope & protected
        records[m].aggregator = bool(deps[m]) and not lexical_owners
        records[m].uses = dict.fromkeys(order[i] for i in indices(lexical_owners|fixed))
        annotations[m] = dict(lexical_owners=lexical_owners.bit_count(),
                              protected_owners=fixed.bit_count(),
                              opaque_ancestors=(scope & opaque).bit_count(),
                              boundary=notes.get(m,''))
    for m in reversed(order):
        for u in deps[m]:
            down[u] |= down[m] | bits[m]
    return {m:v.bit_count() for m,v in down.items()}, annotations


def combine(dirs, dest):
    best = {}
    adjusted = {key:{} for key in ('safe_score','safe_once','delete_once')}
    for d in dirs:
        rev = (d/'roots.txt').read_text().splitlines()[0]
        with (d/'proposals.jsonl').open() as fp:
            for line in fp:
                r = json.loads(line)
                m = r['module']
                for key,table in adjusted.items():
                    if r.get(key,0)>0 and (m not in table or r[key]>table[m][key]):
                        table[m] = dict(revision=rev,**r)
                score = r['local_score']
                if score and (m not in best or best[m]['local_score']<score):
                    best[m] = dict(revision=rev,**r)
    rows = sorted(best.values(),key=lambda r:(-r['local_score'],r['module']))[:100]
    dest.mkdir()
    (dest/'top100.txt').write_text(''.join(r['module']+'\n' for r in rows))
    fields = ['module','revision','loads','local_bytes','local_score','unused','local_drop',
              'local_add','standalone','opaque_ancestors','objects']
    with (dest/'top100.tsv').open('x') as fp:
        writer = csv.writer(fp,delimiter='\t',lineterminator='\n')
        writer.writerow(fields)
        for r in rows:
            writer.writerow([' '.join(r[k]) if isinstance(r[k],list) else r[k] for k in fields])
    for key,table in adjusted.items():
        if not table:
            continue
        candidates = sorted(table.values(),key=lambda r:(-r[key],r['module']))[:100]
        with (dest/(key+'.tsv')).open('x') as f:
            writer = csv.writer(f,delimiter='\t',lineterminator='\n')
            fields = ['module','revision','loads','safe_score','safe_once','safe_affected',
                      'safe_bytes','imports','downstream','safe_objects','delete',
                      'delete_bytes','delete_affected','delete_once','delete_objects','opaque_ancestors']
            writer.writerow(fields)
            for r in candidates:
                writer.writerow([' '.join(r[k]) if isinstance(r[k],list) else r[k] for k in fields])
    print(len(rows),'candidates from',len(best),'positive scores')


def changed_headers(rev, tip, records):
    """Accept only ordinary import-line changes on the selected route."""
    import subprocess

    def git(*args):
        return subprocess.check_output(['git',*args]).decode()

    end = git('rev-parse','--verify','--end-of-options',tip+'^{commit}').strip()
    result = {}
    for path in git('diff','--name-only','-z',rev,end).split('\0'):
        if not path:
            continue
        m = path[4:-5].replace('/','.')
        if not path.startswith('src/') or not path.endswith('.lean') or m not in records:
            raise ValueError('outside route: '+path)
        before,after = (git('show',r+':'+path) for r in (rev,end))
        line = re.compile(r'^import [\w.]+[ \t]*\n',re.M)
        if line.sub('',before)!=line.sub('',after):
            raise ValueError('non-import change: '+path)
        header,_,_,special,_ = scan_text(after)
        for text,parsed in [(before,records[m].imports),(after,header)]:
            if tuple(x.split()[1] for x in line.findall(text))!=tuple(parsed):
                raise ValueError('expected one ordinary import per line: '+path)
        if special or header==records[m].imports:
            raise ValueError('invalid header change: '+path)
        result[m] = header
    return result


def audit_batch(records, changes, dest=None):
    """Check the complete batch against original observations and count avoided loads."""
    if set(changes)-records.keys():
        raise ValueError('change outside inventory')
    graph = {m:records[m].imports for m in sorted(records)}
    order = list(TopologicalSorter(graph).static_order())
    bits = {m:1<<i for i,m in enumerate(order)}
    external = join(bits[m] for m in order if m not in records)
    old,new = {},{}
    losses = Counter()
    for m in order:
        scope = join(old[u] for u in graph.get(m,()))
        old[m] = scope | bits[m]
        imports = changes.get(m,graph.get(m,()))
        if any(not (bits.get(u,0) & scope) for u in imports):
            raise ValueError('not a strict ancestor: '+m)
        retained = join(new[u] for u in imports)
        new[m] = retained | bits[m]
        if m not in records:
            continue
        r = records[m]
        locked = r.special or r.problem or r.aggregator or not r.uses
        need = (scope & external) | join(bits[u] for u in (r.imports if locked else r.uses))
        missing = need & ~retained
        if missing:
            raise ValueError(m+' loses '+order[next(indices(missing))])
        losses[scope ^ retained] += 1
    loads = Counter()
    for mask,n in losses.items():
        for i in indices(mask):
            loads[order[i]] += n
    prices = sorted(((m,n,records[m].size,n*records[m].size) for m,n in loads.items()),
                    key=lambda row:(-row[3],row[0]))
    if dest:
        dest.mkdir()
        with (dest/'prices.tsv').open('x') as out:
            writer = csv.writer(out,delimiter='\t',lineterminator='\n')
            writer.writerow(['module','loads_avoided','source_bytes','aggregate_bytes'])
            writer.writerows(prices)
        print(len(changes),'edits',len(records)-losses[0],'changed closures',
              len(prices),'objects',sum(row[3] for row in prices),'aggregate bytes')
    return prices


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--manifest',type=Path)
    p.add_argument('--cache',type=Path)
    p.add_argument('--out',type=Path)
    p.add_argument('--root',action='append',default=[])
    p.add_argument('--pin',action='append',default=[])
    p.add_argument('--history',type=Path,nargs='+',metavar='JOB_DIR')
    p.add_argument('--self-test',action='store_true')
    p.add_argument('--combine',nargs='+',type=Path)
    p.add_argument('--review',type=int,default=0)
    p.add_argument('--revision')
    p.add_argument('--audit',help='check an import-only tip against --revision')
    p.add_argument('--signer-since')
    args = p.parse_args()
    if args.audit and (not args.revision or args.combine):
        p.error('--audit requires static --revision mode')
    if args.combine:
        if not args.out:
            p.error('specify --out')
        return combine(args.combine,args.out)
    if args.revision:
        if args.out is None or args.manifest or args.history or args.cache:
            p.error('static mode requires --out and no queue paths')
        records,defs,refs,effects,notes,selected,rev = source_graph(args.revision,args.root,args.signer_since)
        runs,annotations = lexical(records,defs,refs,effects,notes)
        if args.audit:
            return audit_batch(records,changed_headers(rev,args.audit,records),args.out)
        rows = analyze(records,selected,args.pin,runs,args.review)
        for r in rows:
            r.update(annotations[r['module']])
        write_report(rows,args.out)
        (args.out/'roots.txt').write_text(rev+'\n'+'\n'.join(selected)+'\n')
        print(rev,len(selected),'roots',len(notes),'opaque leaves')
        return
    if args.self_test:
        fixture()
        return
    if not (args.manifest and args.cache and args.out):
        p.error('supply --manifest, --cache and --out or use --self-test')
    records = read_manifest(args.manifest,args.cache)
    runs = history(args.history,records) if args.history else None
    write_report(analyze(records,args.root,args.pin,runs,args.review),args.out)


if __name__=='__main__':
    main()
