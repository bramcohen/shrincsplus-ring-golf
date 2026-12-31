"""Plan bundles from frozen queue and graph metadata; no Lean invocation."""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from pathlib import Path
import csv, re, subprocess, sys

assert __debug__
folder = Path(sys.argv[1])
dest = Path(sys.argv[2])
def read(name, digest):
    raw = (folder/name).read_bytes()
    assert sha256(raw).hexdigest()==digest
    return raw.decode().splitlines()

sizes = {m:int(s) for m,s,g in csv.reader(read('sizes.tsv','430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13')[1:],delimiter='\t')}
graph = {m:d.split() for m,d in csv.reader(read('graph.tsv','e926aea76d2a81cb516b8241fb8d4cf8cab6ecbd74ca9e7223985ee68f9ce5fc'),delimiter='\t')}
extra = {m:oid for m,g,oid,s in csv.reader(read('extra.tsv','a8ac5a0499af5c70b06d93211b521f65e1f606bfda6679482171a5431d8d8efa'),delimiter='\t')}
hist = {m:int(r) for g,m,t,r in (l.split() for l in read('detail','de2a9ec0c893e3cd85cccb407e78fcfa6240cbe494635e3567020801b85d7a46'))}
rows = {r['name']:r for r in csv.DictReader(read('rest8847.tsv','e3fe11f18badec5ad3e9c09d2a749ad83dfd2b16a2a24786014f67636a038dce'),delimiter='\t')}
lc = {m for m in rows if m.startswith('Uniform2754Load')}
lc |= {'Uniform2754'+s for s in ('Certified ReplayVerified15 ReplayVerified16 ReplayVerified19 ReplayVerified20 ReplayVerified21 FinalJoined21 FinalDirect21 FinalSlips21 FinalCalibrated21 FinalDispatch21 FinalReviewed21 FinalForest ReplayForecast TightLedger ReplayLedger FinalPooled FinalExact').split()}
assert len(lc)==124 and lc<=rows.keys()
live = rows.keys()-lc
S = {m for m in live if rows[m]['group']=='S'}
R = live-S
assert len(S)==7485 and len(R)==1238 and not R&graph.keys()
cpu = {m:round(float(rows[m]['cpu'])*100) for m in live if rows[m]['cpu']!='-'}
rss = {m:int(rows[m]['rss_B']) or hist.get(m,0) for m in cpu}
assert min(rss.values())>0
G=2**30
bill = {m:max(0,cpu[m]-576) if m in cpu else 446 for m in live}
body = {m:(sizes[m]-sum(8+len(d.encode()) for d in graph[m]) if m in S else int(rows[m]['size']))+13 for m in live}
print('sample',len(cpu),len(live)-len(cpu),sum(cpu.values()),sum(bill[m] for m in cpu),sum(body.values()))
print('high',sorted((round(r/G,3),m) for m,r in rss.items() if r>9.5*G))
# Scan for expensive evaluation commands, no dependency extraction.
oid = {m:extra[m] for m in R}
for ref in ('cae8a714ff','6263f64d0','315d20a4c','d4b7c89d3','7c68225eb','c62a59a2c'):
    for l in subprocess.check_output(['git','ls-tree','-rl',ref,'src/']).splitlines():
        _,_,h,n,p=l.split(maxsplit=4)
        m=p.decode()[4:-5]
        if m in S and m not in oid and int(n)==int(rows[m]['size']):
            oid[m]=h.decode()
flags={}
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
    for m,h in sorted(oid.items()):
        cat.stdin.write((h+'\n').encode())
        cat.stdin.flush()
        data=cat.stdout.read(int(cat.stdout.readline().split()[2]))
        assert cat.stdout.read(1)==b'\n'
        flags[m]=len(re.findall(rb'decide\s*\+kernel|eval%|\bnative_decide\b',data))
width=list(Path(sys.argv[3]).glob("*.lean"))
lines=sorted(f'{sha256(f.read_bytes()).hexdigest()} {f.stem}\n' for f in width)
assert sha256(''.join(lines).encode()).hexdigest()=='449500a52ccddd5f60100049ba70fdb640c768549893cd0ca895c437acf79556'
for f in width:
    if f.stem in S:
        flags[f.stem]=len(re.findall(rb'decide\s*\+kernel|eval%|\bnative_decide\b',f.read_bytes()))
print('opaque' ,len(live)-len(flags),'tests',sum(flags.values()),'flagged',sum(v>0 for v in flags.values()))
def tree(ref):
    return {line.split()[3][:-5]:line.split()[2] for line in subprocess.check_output(['git','ls-tree',ref+':src'],text=True).splitlines() if line.endswith('.lean')}
reader=tree('11712f7af062ce19106d37e7a31c6af95b11a8a4')
signer=tree('a2a21a3d01375fc40a1667134a7109e901f8e0e9')
def pick(m):
    sign=rows[m]['group'].startswith('7') if m in R else m.startswith(('Sign','HT','Uniform2752Sign'))
    a,b=(signer,reader) if sign else (reader,signer)
    return a.get(m) or b.get(m)
selected={m:pick(m) for m in R}
missing={m for m,h in selected.items() if not h}
changed={m for m,h in selected.items() if h and h!=extra[m]}
print('coverage R',len(missing),len(changed),'old time',len(changed&cpu.keys()),len(missing&cpu.keys()))
print('subgroups',Counter(rows[m]['group'] for m in missing))
outside=set()
unknown=set()
external=set()
crossed=set()
visible=set(graph)
with subprocess.Popen(['git','cat-file','--batch'],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
    todo=sorted(R)
    while todo:
        m=todo.pop()
        if m in graph:continue
        h=pick(m)
        if not h:
            if m not in R:unknown.add(m)
            graph[m]=[]
            continue
        if m not in R:outside.add(m)
        cat.stdin.write((h+'\n').encode());cat.stdin.flush()
        data=cat.stdout.read(int(cat.stdout.readline().split()[2]))
        assert cat.stdout.read(1)==b'\n'
        deps=[]
        for line in data.decode().splitlines():
            if re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+',line):
                fields=line.split('--')[0].split('/-')[0].split()
                for d in fields[fields.index('import')+1:]:
                    if d.split('.')[0] in ('Mathlib','Lean','Std','Batteries','Init','Aesop','Qq'):
                        external.add(d)
                    else:
                        deps.append(d)
                        if d not in graph:todo.append(d)
        graph[m]=deps
        if m in R:
            sizes[m]=len(data)
            flags[m]=len(re.findall(rb'decide\s*\+kernel|eval%|\bnative_decide\b',data))
            body[m]=len(data)-sum(8+len(d.encode()) for d in deps)+13
        if set(deps)&lc:crossed.add(m)
for m in missing:
    flags.pop(m,None)
print('exterior',len(outside),'unknown',len(unknown),sorted(unknown)[:12],'external',len(external),'lc',len(crossed))
print('R',sum(len(graph[m]) for m in R),sum(body[m] for m in R-missing),'changed size',sum(sizes[m]-int(rows[m]['size']) for m in changed))

@cache
def retained(m):
    return {m} if m not in lc else set().union(*(retained(d) for d in graph[m]))
edges={m:set().union(*(retained(d) for d in ds)) for m,ds in graph.items() if m not in lc}
order=[]
seen=set()
def visit(m):
    if m in seen:return
    seen.add(m)
    for d in sorted(edges[m]):visit(d)
    order.append(m)
for root in ['SecurityBands2752','SecurityClose2752']+sorted(edges):visit(root)
level={}
for m in order:
    level[m]=max((level[d]+(bill[d] if d in live else 18000) for d in edges[m]),default=0)
assert len(level)==len(edges)
def risk(ms):
    return 7*G+sum(max(0,rss.get(m,0)-7*G)+2**25+body[m]*(24576 if '--stress' in sys.argv else 12288) for m in ms)
def design(limit,cap,window,tests):
    groups=[]
    def push(seq,tag):
        cur=[]
        for m in seq:
            cand=cur+[m]
            if cur and (m not in flags or cur[0] not in flags or tag(m)!=tag(cur[0]) or len(cand)>limit or sum(body[x] for x in cand)>cap
                or sum(bill[x] for x in cand)>18000 or risk(cand)>9.75*G
                or sum(flags.get(x,tests) for x in cand)>tests):
                groups.append(cur)
                cur=[]
            cur.append(m)
        if cur:groups.append(cur)
    key=lambda m:level[m]//window
    push(sorted((m for m in order if m in S),key=key),key)
    split=len(groups)
    layer={}
    for m in order:
        layer[m]=max([0]+[layer[d]+(d in R and m not in R) for d in edges[m] if layer[d]>=0])
        if m not in R and not any(layer[d]>=0 for d in edges[m]):layer[m]=-1
    push(sorted((m for m in order if m in R),key=layer.get),layer.get)
    gmap={m:i for i,g in enumerate(groups) for m in g}
    assert len(gmap)==sum(map(len,groups))==len(live)
    emitted=set()
    adj={}
    for m in (sorted((m for m in order if m in visible),key=key)
              +sorted((m for m in order if m not in visible),key=lambda m:(layer[m],m in R))):
        k=gmap.get(m,m)
        pred={gmap.get(d,d) for d in edges[m]}-{k}
        adj.setdefault(k,set()).update(pred)
        assert pred<=emitted
        emitted.add(k)
    # Check again at whole-bundle granularity.
    done={}
    for k,ds in adj.items():
        done[k]=max([0]+[done[d] for d in ds])+(sum(bill[m] for m in groups[k]) if isinstance(k,int) else 0)
    return groups,split,adj,max(done.values())
def report(opts,save=False):
    groups,split,adj,span=design(*opts)
    merged=[g for g in groups if len(g)>1]
    old=sum(sum(8+len(d.encode()) for d in graph[m]) for m in S)
    cost=lambda x:12 if isinstance(x,int) else 8+len(x.encode())
    fresh=sum(sum(map(cost,adj[k])) for k in range(split))
    print("Rcut",sum(sum(8+len(d.encode()) for d in graph[m]) for m in R),sum(sum(map(cost,adj[k])) for k in range(split,len(groups))),sum(len(adj[k]) for k in range(split,len(groups))))
    net=old-fresh-13*len(S)
    print('plan',opts,'S R',split,len(groups)-split,'total',len(groups),'merged',len(merged),
          'inputEdges',sum(len(graph[m]) for m in S),'outputEdges',sum(len(adj[i]) for i in range(split)),
          'header',old,fresh,'net',net,'span',span,'launchGain',576*(738-len(groups)))
    print('maxMerged',max(len(g) for g in merged),max(sum(body[m] for m in g) for g in merged),
          max(sum(bill[m] for m in g) for g in merged),max(risk(g) for g in merged)/G,
          max(sum(flags.get(m,0) for m in g) for g in merged))
    if save:
        assert sum(1 for m in missing if m in cpu)==0
        assert all(0<body[m] for m in live)
        assert all(sum(body[m] for m in g)+sum(map(cost,adj[i])) < 8*2**20
                   for i,g in enumerate(groups) if g[0] not in missing)
        print('status',len(merged),sum(map(len,merged)),sum(m in cpu for g in merged for m in g),
            'observedOnly',sum(all(m in cpu for m in g) for g in merged),
            'model body merged',sum(bill[m] for g in merged for m in g))
        print('outliers',sum(risk(g)>10*G for g in groups),
              'stress', sum(risk(g)+sum(body[m] for m in g)*12288>10*G for g in merged))
        print('credits',sum(min(576,v) for v in cpu.values())+(len(live)-len(cpu)-len(groups))*576)
        assert all(risk(g)<=9.75*G and sum(bill[m] for m in g)<=18000 for g in merged)
        assert not any(d in missing for ds in graph.values() for d in ds)
        def label(i):return f'B{i:03d}' if isinstance(i,int) else i
        assert len(groups)<1000
        lines=['bundle\tgroup\tcount\tbytes\tbody_cs\tpeak_MiB\ttests\tuntimed\tpredecessors\tmembers']
        for i,g in enumerate(groups):
            region='S' if i<split else ','.join(sorted({rows[m]['group'] for m in g}))
            if g[0] in missing:
                lines.append('\t'.join([label(i),'unknown','1','?','?','?','?','1','?',g[0]]))
                continue
            before=' '.join(sorted(map(label,adj[i])))
            lines.append('\t'.join(map(str,[label(i),region,len(g),sum(body[m] for m in g)+sum(map(cost,adj.get(i,()))),
                sum(bill[m] for m in g),(risk(g)+2**20-1)//2**20,sum(flags.get(m,0) for m in g) if set(g)<=flags.keys() else '?',
                sum(m not in cpu for m in g),before,' '.join(g)])))
        for suffix, names in [('outside',outside),('unknown',unknown|missing),('changed',changed)]:
            dest.with_suffix('.'+suffix).write_text(''.join(x+'\n' for x in sorted(names)))
        dest.write_text('\n'.join(lines)+'\n')
        print('digest',sha256(dest.read_bytes()).hexdigest())
for o in [(32,131072,18000,128),(36,155648,18000,192),(40,160000,18000,256)]:
    report(o,o[0]==40)
