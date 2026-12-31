"""Read archived time -l reports. Arguments: H CPU report, queue builds, Mathlib package root."""
import hashlib
import re
import statistics as st
import sys
from pathlib import Path

report = Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(report).hexdigest() == '55cb93656c1da4ede18c5d3bc039ee1c13e96880a67b749ae2ffd717813da7f5'
sample = {m: (float(r), float(u), float(s)) for k,m,r,u,s in
          (row.split() for row in report.decode().splitlines() if row.startswith('8.3 Verifier'))}
names = sorted(sample)
assert len(names) == 81
root = Path(sys.argv[2])
def job(prefix, contains):
    d, = [p for p in root.glob(prefix+'*') if p.is_dir() and (p/(contains+'.log')).is_file()]
    return d
a = job('20261229T161605','VerifierPathLoop2752')
b = job('20261229T172107','VerifierOrderDraw')
c = job('20261230T161023','VerifierPathLoop2752')
d = job('20261230T173545','VerifierPathLoop2752')

def old(m):
    return b if m in {'VerifierOrder2752','VerifierOrderDraw','VerifierOrderParent'} else a

def read(p,m,ext):
    return (p/(m+'.'+ext)).read_bytes()

def size(p,m):
    return (p/(m+'.olean')).stat().st_size

def record(p,m):
    s = read(p,m,'log').decode()
    r,u,k = re.findall(r'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',s)[0]
    assert 'error:' not in s and size(p,m)>0
    def count(field):
        return int(re.search(r'(\d+)\s+'+field,s)[1])
    wait = re.search(r'waited (\d+)s, held (\d+)s',s)
    return (float(r),float(u),float(k),count('maximum resident'),count('page reclaims'),
            count('page faults'),count('involuntary context'),size(p,m),
            *(map(int,wait.groups()) if wait else (0,0)))

runs = [{m: record(p(m),m) for m in names} for p in (old,lambda _:c,lambda _:d)]
for m in names:
    assert runs[0][m][:3] == sample[m]
    assert read(old(m),m,'lean') == read(c,m,'lean') == read(d,m,'lean')

def show(xs):
    return ' '.join(str(round(x,2)) for x in xs)
for i,R in enumerate(runs):
    print('run',i,'totals real user sys reclaims faults involuntary output wait held')
    print(show(sum(v) for j,v in enumerate(zip(*R.values())) if j != 3))
    print('medians incl RSS at index 3',show(map(st.median,zip(*R.values()))))
    print('peak',max(x[3] for x in R.values()),'max cpu',max((x[1]+x[2],m) for m,x in R.items()))
    print('real vs involuntary',round(st.correlation([x[0] for x in R.values()],[x[6] for x in R.values()]),3))
print('trace equality A/C C/D',sum(read(old(m),m,'trace')==read(c,m,'trace') for m in names),
      sum(read(c,m,'trace')==read(d,m,'trace') for m in names))

def manifest(p):
    return {t[0]: t[2] for t in (line.split() for line in
            (p/'MANIFEST.tsv').read_text().splitlines()[1:])}

hc,hd = manifest(c),manifest(d)
deps,ext,changed,origin = {},set(),set(),{}
def walk(m,p):
    if m in deps:
        assert read(p,m,'trace') == read(origin[m],m,'trace')
        return deps[m]
    origin[m]=p
    body = read(p,m,'lean')
    if hashlib.sha256(body).hexdigest()!=hc.get(m) or hc.get(m)!=hd.get(m):
        changed.add(m)
    ds=set()
    for q in re.findall(r'^import (\S+)', body.decode(), re.M):
        if (p/(q+'.lean')).exists():
            ds.update(walk(q,p))
            ds.add(q)
        else:
            ext.add(q)
    deps[m]=ds
    return ds
for m in names:
    walk(m,old(m))
print('union',len(deps),'external',len(ext),sorted(ext)[:12],'changes',len(changed),sorted(changed)[:14])
print('source B',sum(len(read(old(m),m,'lean')) for m in names))
print('same outputs',sum(read(old(m),m,'olean')==read(c,m,'olean')==read(d,m,'olean') for m in names))
common=set.intersection(*(deps[m] for m in names))
def vol(ms):
    return sum(size(origin[m],m) for m in ms)
print('common count/B',len(common),vol(common),'total union B',vol(deps))
costs=[vol(deps[m]) for m in names]
print('min mid max sum',min(costs),st.median(costs),max(costs),sum(costs))
print('largest common',sorted(((size(origin[m],m),m) for m in common),reverse=True)[:7])
print('largest deps',sorted(((size(origin[m],m),m) for m in deps if m not in common),reverse=True)[:7])
for R in runs:
    for field in [1,2,3]:
        print('corr',field,show(st.correlation(v,[R[m][field] for m in names]) for v in
                 (costs,[len(deps[m]) for m in names],[len(read(old(m),m,'lean')) for m in names],
                  [size(c,m) for m in names])))

V=set(names)
assert not any(deps[t]&V for t in deps.keys()-V)
def src(m):
    return read(origin[m],m,'lean')
print('common Mathlib roots',sorted(m for m in common if b'import Mathlib\n' in src(m)))
print('all local direct imports',sum(len(re.findall(rb'^import (\S+)',src(m),re.M)) for m in names))
print('common changes',sorted(changed&common))
for R in runs[1:]:
    t=sorted(x[1]+x[2] for x in R.values())
    print('cpu min 10th median',show((t[0],t[8],t[40])))
    print('user top',sorted([(x[1],m) for m,x in R.items()],reverse=True)[:4])
    print('capped slot fraction',round(sum(min(x[0],x[9]) for x in R.values())/sum(x[0] for x in R.values()),4))
order=sorted(names,key=lambda m:(len(deps[m]),m))
for n in (3,9,27,81):
    groups=[order[j:j+n] for j in range(0,len(names),n)]
    imported=[]
    for i,g in enumerate(groups):
        reach=set.union(*(deps[m] for m in g))-set(g)
        for j in reversed(range(i)):
            if reach.intersection(groups[j]):
                reach.update(groups[j])
                reach.update(imported[j])
        imported.append(reach)
    print(n,'modules per group, maximum source bytes, repeated imported bytes, savings at 7.2 and 80%')
    print(max(sum(len(src(m)) for m in g) for g in groups),sum(map(vol,imported)),
          round((81-len(groups))*7.2*.8,2))
    if n==9:
        print('batch starts',*(g[0] for g in groups))
math=Path(sys.argv[3])
ms=[q.replace('.','/') for q in re.findall(r'^public import (Mathlib\.\S+)',(math/'Mathlib.lean').read_text(),re.M)]
print('Mathlib imports',len(ms),len(set(ms)))
for s in ('.olean','.olean.private','.olean.server'):
    ps=[math/'.lake/build/lib/lean'/(m+s) for m in sorted(set(ms))]
    sizes=[p.stat().st_size for p in ps if p.is_file()]
    print(s,len(sizes),sum(sizes))

def direct(m):
    return set(re.findall(r'^import (\S+)',src(m).decode(),re.M))
def counterfactual(extra):
    memo={}
    def visit(m):
        if m not in memo:
            xs=direct(m)
            if m=='VerifierCopyHigh':
                xs=(xs-{'SignHistoryBitmapUpdate'})|extra
            r=set(xs&deps.keys())
            for x in xs&deps.keys():
                r.update(visit(x))
            memo[m]=r
        return memo[m]
    absent=[m for m in names if 'Alias29PortProb' not in visit(m)]
    print('no PortProb',len(absent),'remaining',sorted(V-set(absent))[:6])
    print('removed at CopyHigh',len(deps['VerifierCopyHigh']-visit('VerifierCopyHigh')),
          vol(deps['VerifierCopyHigh']-visit('VerifierCopyHigh')))
    print('avoided aggregate B',sum(vol(deps[m]-visit(m)) for m in names))
    print('other full roots',sorted(m for m in memo if 'Mathlib' in direct(m))[:9])
    print('batch free of root',sum(set(g).issubset(absent) for g in
          (order[j:j+9] for j in range(0,81,9))))
counterfactual({'Alias29Rv'})

aligned=[i for i in range(36) if (16648+104*i)%64==0]
print('aligned',aligned,'tail',36*36-8*len(aligned))
for R in runs:
    print('PathLoopDigits user',R['VerifierPathLoopDigits'][1])
print('no alternate explicit signer references',sorted(m for m in names if b'Signer.' in src(m)))
print('common removal',len(deps['VerifierCopyHigh']-deps['VerifierImage2752']-{'VerifierImage2752'}))
