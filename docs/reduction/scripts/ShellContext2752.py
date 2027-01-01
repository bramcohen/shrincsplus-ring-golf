"""Print disjoint shell trials from the RoleComparison snapshot and its --files output."""
from collections import defaultdict,Counter
from pathlib import Path
from hashlib import sha256,sha1
from graphlib import TopologicalSorter
import sys,re,json

p=Path(sys.argv[1])
def rows(file,pin):
    t=(p/file).read_bytes()
    assert sha256(t).hexdigest()==pin
    return map(json.loads,t.splitlines())

roles=Path(sys.argv[2]).read_text().splitlines()
cost={r[1]:int(r[3]) for r in map(str.split,roles) if r[0]=='plan' and r[4]=='reduction'}
assert len(cost)==2434 and sum(cost.values())==6053311
g={m:set(i) for m,ns,i,*_ in rows('ourcounts','0a729e6d64ee1b0942611f146b847e65c2bf5b1ce7ec73651c0fb12dce46b19d')}
blobs={m:b for m,k,b,*_ in rows('all-commands','fb48a117c2744aa0327fd5d74391f4ed143dcf8ab138b337b5a9532007b50eb9')}
def size(s):
    return len(s.encode())
def family(m):
    a=re.sub('^Uniform275[24]','',m)
    return re.match('[A-Z][a-z]*',a)[0] if re.match('[A-Z]',a) else a

text={}
pool=defaultdict(set)
parts={}
for m in cost:
    data=(p/'hand-src'/(m+'.lean')).read_bytes()
    assert sha1(b'blob %d\0'%len(data)+data).hexdigest()==blobs[m]
    s=text[m]=data.decode()
    if m in {'Reader'+a+'2752' for a in ('Grid','GridP','GridPPop','Path','PathPop','Residual','Population','PopulationGates')} or m in {
            'Uniform2752ReaderPopulationPath','Uniform2752ReaderPhysical','Uniform2752ReaderLogAssembly',
            'Uniform2754TransportBottomDriverOuterServiceNormalized'}:
        continue
    if re.search(r'^(?:private |local notation|attribute \[instance|syntax )',s,re.M):
        continue
    imp=re.match(r'(?:import [\w.]+\n)+',s)
    if not imp or set(imp[0].split()[1::2])!=g[m]:
        continue
    rest=s[imp.end():]
    doc=re.match(r'(?:\s*/-!.*?-\/)?\s*',rest,re.S)[0]
    tail=rest[len(doc):]
    pre=''
    ends=[]
    keys=[]
    for line in tail.splitlines(keepends=True):
        v=line.strip()
        if re.fullmatch(r'namespace [\w.]+',v):
            ends.append('end '+v.split()[1])
        elif v in ('section','noncomputable section'):
            ends.append('end')
        elif v and not (re.fullmatch('open [^;]+',v) or re.fullmatch(r'set_option [\w.]+ \w+',v)):
            break
        pre+=line
        if not v or not ends or size(pre)<120:
            continue
        end='\n'.join(reversed(ends))+'\n'
        if not tail.endswith('\n'+end):
            continue
        key=(family(m),pre,end)
        keys.append(key)
    if keys:
        parts[m]=(imp[0],doc,tail,keys)

# Non-candidates first. Only ready modules may be pulled into the current block.
sort=TopologicalSorter(g)
sort.prepare()
ready=set()
def update():
    for m in sort.get_ready():
        ready.add(m)
        if m in parts:
            for k in parts[m][3]:
                pool[k].add(m)
def take(m):
    ready.remove(m)
    if m in parts:
        for k in parts[m][3]:
            pool[k].remove(m)
    sort.done(m)
    update()

def pack(block,key):
    fam,pre,end=key
    imports={}
    docs=''
    bodies=''
    for m in block:
        imp,doc,t,_=parts[m]
        for item in imp.splitlines(True):
            if item.split()[1] not in block:
                imports[item]=None
        docs+=doc
        assert t.startswith(pre) and t.endswith(end)
        bodies+='section\n'+t[len(pre):-len(end)]+'end\n'
    target=block[0]
    out={target:''.join(imports)+docs+pre+bodies+end}
    out.update({m:'import '+target+'\n' for m in block[1:]})
    return out

stats=defaultdict(Counter)
changed={}
blocks=[]
update()
while ready:
    m=min(ready,key=lambda n:(n in parts,n))
    take(m)
    if m not in parts:
        continue
    block=[m]
    n=size(text[m])
    for key in reversed(parts[m][3]):
        if not pool[key]:
            continue
        while pool[key] and len(block)<16:
            c=min(pool[key])
            if n+size(text[c])>65536:
                break
            block.append(c)
            n+=size(text[c])
            take(c)
        if len(block)==1:
            continue
        out=pack(block,key)
        new=sum(map(size,out.values()))
        if new<n:
            changed.update(out)
            blocks.append(block)
            b=sum(cost[x] for x in block)
            stats[key[0]].update(dict(groups=1,files=len(block),raw=n,planned=b,new=new,
                                      scale=b*(n-new)//n))
        break
assert not sort.is_active()
newgraph=g.copy()
for m,s in changed.items():
    newgraph[m]=set(re.findall('^import ([\\w.]+)$',s,re.M))
tuple(TopologicalSorter(newgraph).static_order())
for b in blocks:
    assert newgraph[b[0]]==set.union(*(g[x] for x in b))-set(b)
    assert all(newgraph[m]=={b[0]} for m in b[1:])
total=Counter()
for a in stats.values():
    total.update(a)
for k,a in sorted(stats.items(),key=lambda z:-z[1]['raw'])[:10]+[('ALL',total)]:
    print(k,*(a[x] for x in ('groups','files','raw','planned','new')),a['raw']-a['new'],a['scale'],a['planned']-a['new'])
print(sha256(''.join(m+'\0'+s+'\0' for m,s in sorted(changed.items())).encode()).hexdigest())
if len(sys.argv)==4:
    d=Path(sys.argv[3])
    d.mkdir()
    for m,t in changed.items():
        (d/(m+'.lean')).write_text(t)
    (d/'groups').write_text(''.join(' '.join(b)+'\n' for b in blocks))
