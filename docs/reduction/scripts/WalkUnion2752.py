"""Replay the S ledger together with the source branch for both retained suppliers."""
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
    return {line.split()[3][4:-5]: line.split()[2] for line in
            subprocess.check_output(['git','ls-tree','-r',ref,'src/']).decode().splitlines()
            if line.endswith('.lean')}


def run(folder, reader, launches=None, tickets=False, small=False, uniform=False):
    def ledger(filename,digest):
        path = folder / filename
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest
        return list(csv.reader(path.read_text().splitlines(),delimiter='\t'))

    fixed = {m:d.split() for m,d in ledger('graph.tsv',
        'e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc')}
    times = ledger('rest8847.tsv',
        'e3fe11f18badec5ad3e9c09d2a749ad83dfd2b16a2a24786014f67636a038dce')
    cpu = {m:max(0,round(float(t)*100)-576) for m,_,_,t,*_ in times[1:] if t!='-'}
    size = {m:int(n) for m,_,n,*_ in times[1:]}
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
        return re.findall(r'(?m)^import (\w+)', data.decode())

    def close(start, flags):
        work = list(start)
        found = set()
        while work:
            m = work.pop()
            if m in found:
                continue
            found.add(m)
            d = deps(m)
            if 'Q' in flags and m=='SourceWalkGrid2752':
                assert d[3:]==[shift+'Light'+v for v in ['PriceThree','FourOnce','FiveTotal']]
                d=d[:3]
            if 'L' in flags and m=='Uniform2754LightLargeTickets':
                d=['Uniform2754LightJoinedSplit']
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
                d = d[:1 if 'U' in flags else 2]+['Uniform2752WalkGuardGrid']
            work.extend(d)
        return found

    def report(label, names):
        digest = hashlib.sha256(''.join(x+'\n' for x in sorted(names)).encode()).hexdigest()
        group = names & fixed.keys()
        print(label,len(names),sum(size[m] for m in group),
              sum(cpu[m] for m in group & cpu.keys())/100,len(group-cpu.keys()),
              sum(raw.get(m,0) for m in names-group),len(names-group-raw.keys()),digest)
        if launches and group:
            with launches.open() as file:
                print('whole bundles',sum(set(x['members'].split())<=group
                      for x in csv.DictReader(file,delimiter='\t')))

    assert close(core,'') == fixed.keys()
    flags = ''
    scenarios = list(zip('COPF',['CW3','OW','PX','WF']))
    if tickets:
        scenarios.append(('L','LT'))
    if small:
        assert tickets
        scenarios.append(('Q','WQ'))
    if uniform:
        assert small
        scenarios.append(('U','WU'))
    for flag,label in scenarios:
        old = close(roots,flags)
        flags += flag
        new = close(roots,flags)
        assert new <= old
        cut = old-new
        if flag == "U":
            cut.discard("Lean")
        if flag=='C':
            cut &= fixed.keys()
        if flag=='O':
            cut = {m for m in cut if m.startswith(p)}
            fallback = {m for m in old-close(roots,'COK') if m.startswith(p)}
            report('OW fallback',fallback)
        report(label,cut)
    other = close(roots,flags)-fixed.keys()-{'Init','Mathlib','Lean','Std'}
    report('non-S',other)
    # Keep the original per-file body. Share only complete matching scope prefixes.
    omitted = {warm+'Trace'+x for x in ['Total','Final','EndTotal','Limited']}
    omitted |= {shift+x for x in ('Warm','Invoice','Joined','EventScope','Compressed',
               'ReplayTotal','SlicedTotal','Whole','Forecast','LightJoined')}
    if tickets:
        omitted.add('Uniform2754LightLargeTickets')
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
        ds = deps(m)
        if tickets and m=='Uniform2754LightLargeTickets':
            ds=['Uniform2754LightJoinedSplit']
        if small and m=='SourceWalkGrid2752':
            ds=ds[:3]
        if m==shift+'LightJoined':
            ds = ds[:1 if uniform else 2]+['Uniform2752WalkGuardGrid']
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
    repeated = [m for group in schedule for m in group[1:]]
    saved = sum(sum(len(l.encode())+1 for l in heads[m])+tail[m]-13 for m in repeated)
    print('WH',len(schedule),sum(len(g)>1 for g in schedule),len(repeated),saved,
          hashlib.sha256(''.join(' '.join(g)+'\n' for g in schedule).encode()).hexdigest())
    print('absent',sorted(other-raw.keys()))
    docs = 0
    # Estimate an injective rename of long declaration names only.
    from collections import Counter
    counts = Counter()
    decls = Counter()
    uses = Counter()
    files = 0
    for m,x in loaded.items():
        if m in omitted or m.startswith(warm+'TraceSlice') or m==warm+'TraceLight':
            continue
        x = re.sub(r'(?ms)^/-((?!/-|-/).)*?-/', '--',x)
        if '/-' in x or '-/' in x or '"""' in x:
            continue
        files += bool(x)
        for l in x.splitlines():
            if l.startswith(('import ','namespace ','section','end','set_option ','open ','noncomputable section','local notation ')) or any(t in l for t in ('--','"',chr(96),'«','\t','syntax','macro','notation')):
                continue
            match = re.match(r'^(?:(?:private|noncomputable|protected) )*(?:theorem|def|abbrev|lemma) ([a-z][A-Za-z0-9_]{5,})(?=[ (:])',l)
            if match:
                decls[match[1]]+=1
            uses.update(re.findall(r"\b[a-z][A-Za-z0-9_]{5,}\b(?!')",l))
            if l.startswith('#'):
                continue
            counts['lines']+=1
            if not l.strip():
                counts['blank']+=len(l)+1
                continue
            counts['indent']+=(len(l)-len(l.lstrip(' ')))//2
            counts['comma']+=l.count(', ')
            counts['colon']+=len(re.findall(r'(?<=[\w)\]}]) :(?= )',l))
            counts['assign']+=2*len(re.findall(r'(?<=[\w)\]}]) := (?=[\w(\[])',l))
            counts['symbols']+=2*len(re.findall(r'(?<=[\w)\]}]) (?:→|↔|∧|∨|≤|≥|≠|=|\+|\*|<|>|∈|∩|∪|⇒|=>) (?=[\w(\[])',l))
    candidates = sorted(k for k,v in decls.items() if v==1)
    print('WN',files,len(candidates),sum(len(k)-4 for k in candidates),
          sum((len(k)-4)*uses[k] for k in candidates),
          sum((len(k)-4)*min(4,uses[k]) for k in candidates))
    print('spaces',counts,sum(counts.values())-counts['lines'])
    docs_files = 0
    for m,x in loaded.items():
        if m in omitted or m.startswith(warm+'TraceSlice'):
            continue
        blocks = re.findall(r'(?ms)^/(?:-!|--)(?:(?!/-|-/).)*?-/[ \t]*\n',x)
        docs += sum(len(v.encode()) for v in blocks)
        docs_files += bool(blocks)
    print('WD',docs_files,docs)
    manifest = subprocess.check_output(['git','show',main+':tables/EXCLUDED.csv']).decode()
    excluded = {r['module']:int(r['bytes']) for r in csv.DictReader(manifest.splitlines())}
    print('excluded bytes',sum(excluded[m] for m in other-raw.keys()))
    prefixes = ('Source','Retain','Uniform2752WalkGuard','Uniform2752Retain')
    for flag in (True,False):
        names = [m for m in other if m.startswith(prefixes)==flag]
        print('old prefixes',flag,len(names),sum(raw.get(m,0) for m in names))
    reader.stdin.close()


if __name__ == '__main__':
    with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
        args = [Path(x) for x in sys.argv[1:] if x not in ('--tickets','--small','--uniform')]
        run(args[0],proc,args[1] if len(args)>1 else None,'--tickets' in sys.argv,'--small' in sys.argv,'--uniform' in sys.argv)
