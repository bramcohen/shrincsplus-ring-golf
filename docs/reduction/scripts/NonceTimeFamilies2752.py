"""Residual family dominators. Graph reader adapted from WalkSigner2752 at 2d58e6319."""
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

    graph = {}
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
            graph[m]=set(d)
            work.extend(d)
        return found



    assert close(core,'') == fixed.keys()
    base = close(core,'COPF')
    both = close(roots,'COPF')
    extra = both-fixed.keys()
    missing = extra-raw.keys()
    reentered = (both-base)&fixed.keys()
    assert (len(extra),len(missing),len(reentered))==(776,10,86)
    excluded = subprocess.check_output(['git','show',main+':tables/EXCLUDED.csv'],text=True)
    prices = {r['module']:int(r['bytes']) for r in csv.DictReader(excluded.splitlines())}
    estimated = sum(prices[m] for m in missing)
    measured = sum(raw[m] for m in extra-missing)
    assert (estimated,measured)==(179999,2620229)
    reader.stdin.close()
    return {m:graph[m] for m in both},fixed,extra

with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
    g,fixed,extra=run(Path(sys.argv[1]),proc)
from pathlib import Path
from collections import Counter, defaultdict
import graphlib
def read(path,digest):
    data=Path(path).read_bytes()
    assert hashlib.sha256(data).hexdigest()==digest
    return data.decode().splitlines()
s=read(sys.argv[2],"e3fe11f18badec5ad3e9c09d2a749ad83dfd2b16a2a24786014f67636a038dce")
rows={r["name"]:r for r in csv.DictReader(s,delimiter="\t") if r["group"]=="S"}
p="Uniform2754"
lc={m for m in rows if m.startswith(p+"Load")} | {p+x for x in "Certified ReplayForecast TightLedger ReplayLedger FinalPooled FinalExact".split()} | {p+"Final"+x for x in "Joined21 Direct21 Slips21 Calibrated21 Dispatch21 Reviewed21 Forest".split()} | {p+"ReplayVerified"+str(i) for i in (15,16,19,20,21)}
S=rows.keys()-lc
assert len(S)==7485
print('removed',len(S-g.keys()),'lc gone',len(lc-g.keys()))
S&=g.keys()


from build import header_imports
manifest=read(sys.argv[3],"a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce")
redirect={'Uniform2752OwnerStops':'Uniform2752CarryPath','HT3LaunchImageCalls':'HT3LaunchCallTrace','Uniform2752JoinLeafDet':'Uniform2752JoinLeafBuild'}
boundary=set()
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
    for role,m,h,size in map(str.split,manifest):
        if role=='extra':continue
        proc.stdin.write((h+'\n').encode());proc.stdin.flush()
        assert int(proc.stdout.readline().split()[2])==int(size)
        t=proc.stdout.read(int(size)).decode()
        assert proc.stdout.read(1)==b'\n'
        boundary.update(redirect.get(d,d) for d in header_imports(t) if redirect.get(d,d) in fixed)
    proc.stdin.close()
print("boundary",len(boundary))
assert len(boundary)==213 and boundary<=g.keys()
g['signer']=boundary
order=list(graphlib.TopologicalSorter({m:sorted(v) for m,v in sorted(g.items())}).static_order())
print(len(g),len(order),len(S),len(lc),len(set(order)-g.keys()))
body={m:max(0,round(float(rows[m]["cpu"])*100)-576) for m in S if rows[m]["cpu"]!="-"}
clients=defaultdict(set)
for m in g:
    for d in g[m]:
        clients[d].add(m)
dom={}
owned=defaultdict(set)
for m in reversed(order):
    dom[m]={m}|(set.intersection(*(dom[d] for d in clients[m])) if clients[m] else set())
    if m in S:
        for d in dom[m]:
            owned[d].add(m)
def stat(x):
    return sum(body[m] for m in x if rows[m]['cpu']!="-")/100,len(x),sum(rows[m]['cpu']=="-" for m in x),sum(int(rows[m]['size']) for m in x)
print("retained",stat(S))
deleted=rows.keys()-lc-S
print("deleted",len(deleted),sum(int(rows[m]['size']) for m in deleted),
      sum(rows[m]['cpu']=='-' for m in deleted),
      round(sum(max(0,float(rows[m]['cpu'])-5.76) for m in deleted if rows[m]['cpu']!='-'),2))
seen=set()
for a,m in sorted([(stat(x),m) for m,x in owned.items()],reverse=True):
    if a[0]<30:break
    if owned[m]&seen:continue
    seen |= owned[m]
    print(a,m)
for m in ["Uniform2754ChainWarmProofQ3","Uniform2754ChainRadiusProofTenInvoice","Uniform2754SmallCertified"]:
    print(m,sorted(clients[m]))
