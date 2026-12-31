"""Compare role allocations using count-only inventories. Optional recount reads a stream without extraction to disk."""
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
import json
import re
import runpy
import sys

p = Path(sys.argv[1])
detail = '--files' in sys.argv
recount = '--recount' in sys.argv
sys.argv=sys.argv[:2]
with redirect_stdout(StringIO()):
    model=runpy.run_path(str(Path(__file__).with_name('ResidualMix2752.py')))
raw,cost,parts = (model[k] for k in ('raw','cost','parts'))

def load(name,digest):
    data=(p/name).read_bytes()
    assert sha256(data).hexdigest()==digest
    return list(map(json.loads,data.splitlines()))

leader=load('leadercounts','fd7c25a66ffe044c58078aa3107da897d41cded90378e0af29dd1adda9c07e21')
meta=load('ourcounts','0a729e6d64ee1b0942611f146b847e65c2bf5b1ce7ec73651c0fb12dce46b19d')
assert len(leader)==984 and len(meta)==16027

def literallen(data):
    return sum(len(m[0]) for m in re.finditer(rb'0x[\da-fA-F]+|[0-9]+|"[^"\n]{100,}"',data))

def names(t,tag):
    return re.findall(r"^(?:(?:private|protected|noncomputable) +)*(?:"+tag+r") +([\w.']+)",t,re.M)

if recount:
    # Read the pinned accepted submission only as an in-memory archive stream.
    import tarfile
    expected={r[0]:r for r in leader}
    with tarfile.open(fileobj=sys.stdin.buffer,mode='r|') as tree:
        for entry in tree:
            if entry.isdir():
                continue
            assert entry.isfile() and entry.name in expected
            data=tree.extractfile(entry).read()
            t=data.decode()
            row=[entry.name,len(data),literallen(data),
                 sum(len(l) for l in data.splitlines() if len(l)>900),
                 re.findall(r'^(?:public )?import\s+([\w.]+)',t,re.M),
                 names(t,'theorem|lemma'),names(t,'def|abbrev|structure|inductive')]
            assert expected.pop(entry.name)==row
    assert not expected
    from hashlib import sha1
    blobs={n:b for n,k,b,z,hits in map(json.loads,open(p/'all-commands'))}
    for n,ns,im,m,a in meta:
        data=(p/'hand-src'/(n+'.lean')).read_bytes()
        assert sha1(b'blob %d\0'%len(data)+data).hexdigest()==blobs[n]
        t=data.decode()
        assert ns==re.findall(r'^namespace +([\w.]+)',t,re.M)[:2]
        assert im==re.findall(r'^(?:public )?import +([\w.]+)',t,re.M)
        assert m==len(re.findall(r'\b(?:MachineState|RiscvZkvm|RV64|rv64|Riscv|MemPred|RegFile|byteAt|runBlock|loadWord|execInstr|Machine)\b',t))
        assert a==literallen(data)
    print('Recounted',len(leader),len(meta))

def accepted(path,imports):
    folder,_,file=path.rpartition('/')
    if file.startswith('Budgets') or not folder:
        return 'assembly'
    if folder.endswith('/Machine') and file.startswith(('Field','TreeLeafField','NttRun','MemPred','LeafMath','Base.','Rv.','RvPath','RvTactic')):
        return 'support'
    if folder.endswith('/Machine'):
        return 'support' if '/M167_' in folder else 'machine'
    if '/Bgs4/' in folder or folder.endswith('/S54'):
        return 'reduction'
    if folder.endswith('/M167_2832'):
        return 'reduction' if file.startswith('Repeat') else 'count'
    if folder.endswith(('/S54W','/S54F')):
        return 'count'
    if file.startswith(('UnsentBind','UnsentBill','UnsentLeak','UnsentPlant')):
        return 'reduction'
    if file.startswith(('Unsent','Search','Wots','Bud','Count','CostLevel','CostSearch','SkelCorrHt')) or (folder.endswith('/Match') and file.startswith('Pair') and not file.startswith('Paired')):
        return 'tree'
    if file.startswith(('SkelSolution','Budgets','Closing')):
        return 'assembly'
    if file.startswith(('SkelCorr','Correct','Codec','Signer','Program','SkelCodec','SkelScheme')):
        return 'machine'
    if file.startswith(('Infra','Params','SkelParams','Wire','Digest','Scheme','CosetNTT','FracCodec')):
        return 'support'
    if file.startswith(('Red','Bind','NumSec','Transfer','Pk','Salt','Surv','Spike','Sm','Security')):
        return 'reduction'
    if file.startswith(('Pair','CodeW','Unsent','Path','Search','Fire','Cen','Cost','Count','Bud','J','Half')):
        return 'count'
    return 'machine' if any('.Machine.' in x for x in imports) else 'reduction'

def ours(n,spaces,imports,hits):
    ns=(spaces or [''])[0]
    if n.startswith(('SecurityBands','SecurityClose','Images2752')):
        return 'assembly'
    if n.startswith(('Uniform2754Load','WarmPolicy','Match_CodeW')):
        return 'count'
    if n.startswith(('Alias29PortPair','Uniform2752LowTables','Uniform2752Child','Alias29Search','HT3','Top2752','Uniform2752Top','Uniform2752Reuse')) or ns.startswith(('Uniform2752.ChildRepair','Uniform2752.Reuse','Alias29.SearchCost')):
        return 'tree'
    if n.startswith(('Alias29Sr','Alias29TreeChain')):
        return 'machine'
    if n.startswith(('Uniform2754Paired','Uniform2752Paired','Alias29Paired','Alias29Cached','Alias29Eval','Uniform2752Fusion','Uniform2754Fusion','Uniform2752Chain','Uniform2752Walk','Uniform2752LocalFour','Uniform2752Columns','Uniform2752Quiet')):
        return 'count'
    if ns.startswith(('ShrincsGolfCandidate.M167_2832.Machine','Alias29.Images.Field','Alias29.Integer.')) or n.startswith(('Alias29Rv','Alias29Field')):
        return 'support'
    if ns.startswith(('Alias29.U2752.', 'Alias29.Images.', 'ShrincsGolfCandidate.S2795.Machine')) or n.startswith(('Sign','Verifier','Keygen','HT3','Top2752','Owner','R9','R3','R2','Alias29Sr')):
        return 'machine'
    if ns.startswith(('Uniform2754.Compiler','Uniform2754.Menu.Transport','Short2755.Primary.Grid','Short2755.Primary.Trio')) or n.startswith(('Reader','Uniform2752Reader','Uniform2752Nonce','Uniform2752Player')):
        return 'reduction'
    if ns.startswith(('Short2755.Primary.RootGame.Alias29.Reentry','Short2755.Primary.RootGame.Alias29.Contacts','Uniform2754.Chain','WarmCore','RadiusMini','Uniform2752.Reuse','Alias29.SearchCost')) or n.startswith(('Heavy','Uniform2752Interior','Uniform2752Retain','Uniform2752Large','Uniform2752Final','Uniform2754Chain','Product','Source','Retain','Uniform2752Heavy','Uniform2752Low')):
        return 'count'
    if n.startswith(('Alias29Pin','Alias29Contacts','Alias29Pair','Alias29Fast','Uniform2754Outside','Uniform2754HighSource','Uniform2754Late','Uniform2754Ordinary','Uniform2754Load','Uniform2754Rim','Uniform2754Small','Uniform2754Incomplete')):
        return 'count'
    if hits or any('.Machine.' in x for x in imports):
        return 'machine'
    if ns.startswith(('Short2755','Uniform2754','Uniform2752','Alias29')):
        return 'reduction'
    return 'support'

left,right=Counter(),Counter()
inclusive=[Counter(),Counter()]
groups=Counter()
rolefolders=defaultdict(Counter)
family=model['family']
markers=Counter()
splits=defaultdict(Counter)
filecounts=Counter()
for path,z,a,long,imports,th,defs in leader:
    k=accepted(path,imports)
    filecounts['accepted',k]+=1
    if k=='count':
        folder,file=path.split('/')[-2:]
        label=folder if folder!='Match' else next((v for v in ('Paired','CodeW','Path','J') if file.startswith(v)),'other')
        splits['accepted',label]['tables' if a*4>=z else 'other']+=z
        splits['accepted',label]['files']+=1
    inclusive[0][k]+=z
    rolefolders[path.rpartition('/')[0]][k]+=z
    if a*4>=z:
        k='tables'
    left[k]+=z
    if detail:
        print('accepted',path,k,z,accepted(path,imports),(th or defs or ['-'])[-1],','.join(imports))
for n,ns,imports,hits,a in meta:
    if n not in cost:
        continue
    assert int(parts[n][0])==a
    k=ours(n,ns,imports,hits)
    filecounts['plan',k]+=1
    inclusive[1][k]+=cost[n]
    if k=='count':
        f=family(n)
        if f.startswith('Chain'):
            f='Chain'
        if f.startswith('FinalP') or f=='ProductScalar':
            f='FinalP and ProductScalar'
        groups[f]+=cost[n]
        splits['plan',f]['tables' if a*4>=raw[n] else 'other']+=cost[n]
        splits['plan',f]['files']+=1
    if k=='reduction' and n.startswith(('Reader','Uniform2752Reader','Uniform2752Nonce','Uniform2754Transport')):
        markers['reader/nonce/transport']+=cost[n]
    if 'Fusion' in n:
        markers['Fusion']+=cost[n]
    if a*4>=raw[n]:
        k='tables'
    right[k]+=cost[n]
    if detail:
        print('plan',n,k,cost[n],ours(n,ns,imports,hits),parts[n][-2],','.join(imports))
paper=Counter()
for line in Path(__file__).parents[1].joinpath('StepCensus2752.md').read_text().splitlines():
    r=line.strip('| ').split(' | ')
    if len(r)<8 or r[3]!='4':
        continue
    m=re.search(r' · FS (\S+) (\d+) B /',r[7])
    if m and not m[1].startswith('Z'):
        sec=int(r[0].split('.')[0])
        paper['count' if sec in (3,6) else 'machine' if sec in (7,8) else 'reduction']+=int(m[2])
assert sum(paper.values())==cost['Unwritten']
paper['assembly']+=cost['Packaging']+cost['Import allowance']
right.update(paper)
inclusive[1].update(paper)
assert sum(left.values())==33358117 and sum(right.values())==58155384
print('allowances',paper)
for k in sorted(left.keys()|right.keys()):
    print(k,left[k],right[k],right[k]-left[k],inclusive[0][k],inclusive[1][k])
groups['Unwritten']=paper['count']
assert sum(groups.values())==inclusive[1]['count']
print(groups.most_common(19),markers,groups['PairedLow'])
print('sensitivity',inclusive[1]['count']-paper['count']-inclusive[0]['count']-inclusive[0]['tree'])
print('gap',sum(right.values())-sum(left.values()))
for folder,v in rolefolders.items():
    print(folder,dict(v))

print(filecounts)
for k,v in sorted(splits.items()):
    if v['tables']+v['other']>800000:
        print(*k,v['files'],v['tables'],v['other'])
