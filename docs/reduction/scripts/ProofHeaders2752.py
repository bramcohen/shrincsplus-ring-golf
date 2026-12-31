"""Price conditional colocation and proof abstractions over pinned hand source."""
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from hashlib import sha1
from io import StringIO
from pathlib import Path
import json
import re
import runpy
import sys

p = Path(sys.argv[1])
with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('ResidualMix2752.py')))
cost, raw, family, kind = (model[k] for k in ('cost','raw','family','kind'))
sources = {n:b for n,k,b,z,_ in map(json.loads,open(p/'all-commands'))}
budget = Counter()
groups = defaultdict(list)
for n in sorted(cost.keys() & raw.keys()):
    if kind(n) != 'hand':
        continue
    f = family(n)
    budget[f] += cost[n]
    data = (p/'hand-src'/(n+'.lean')).read_bytes()
    assert sha1(b'blob %d\0'%len(data)+data).hexdigest() == sources[n]
    t = re.sub(r'/-.*?-/|--[^\n]*', ' ', data.decode(), flags=re.S)
    lines = [x.rstrip() for x in t.splitlines() if x.strip()]
    pre = []
    for line in lines:
        if line.startswith('import '):
            groups[f,'imports',line].append((n,len(line.encode())+1))
        elif line.startswith(('namespace ','open ','set_option ','variable ','noncomputable section')):
            pre.append(line)
        elif line.startswith(' ') and pre and pre[-1].startswith('variable '):
            pre[-1] += ' '+line.strip()
        else:
            break
    if pre:
        key = '\n'.join(pre)
        groups[f,'prefix',key].append((n,max(0,len(key.encode())-20)))
    for m in re.finditer(r"^(?:private +)?(?:lemma|theorem) +([\w'.]+)(.*?)(?=^\S|\Z)",t,re.M|re.S):
        head,sep,body = m[2].partition(':= by')
        body = ' '.join(body.split())
        if not sep or len(body)<100:
            continue
        names = {}
        def number(match):
            return names.setdefault(match[0],'@'+str(len(names)))
        key = re.sub(r"\b\d+\b",number,body)
        size = len(body.encode())-48-sum(len(x)+1 for x in names)
        if size>0:
            groups[f,'script',key].append((n,size))
gains = defaultdict(Counter)
examples = []
for (f,k,key),items in groups.items():
    # Partition files into hypothetical packs of at most 16 occurrences.
    amounts = [z*cost[n]//raw[n] for n,z in items]
    cut = sum(v for j,v in enumerate(amounts) if j%16)
    if cut:
        gains[f][k] += cut
        examples.append((cut,f,k,items[0][0],items[1][0],len(items)))
for f,v in budget.most_common(10):
    print(f,v,*[gains[f][k] for k in ('imports','prefix','script')])
print(sum(gains.values(),Counter()))
for k in ('imports','prefix','script'):
    print(k,sorted((x for x in examples if x[2]==k),reverse=True)[:3])

# Greedy topological order with a preference for continuing the same prefix.
from graphlib import TopologicalSorter
import heapq

graph = {}
for n,b in sources.items():
    data = (p/'hand-src'/(n+'.lean')).read_bytes()
    assert sha1(b'blob %d\0'%len(data)+data).hexdigest()==b
    t = re.sub(r'/-.*?-/|--[^\n]*',' ',data.decode(),flags=re.S)
    graph[n] = {x for s in re.findall(r'^import +(.+)$',t,re.M) for x in s.split() if x in sources}
prefix = {n:(f,key,z) for (f,k,key),items in groups.items() if k=='prefix' for n,z in items}
order = TopologicalSorter(graph)
order.prepare()
ready = set()
bykey = defaultdict(list)
queue = []
pack = []
saved = Counter()
freq = Counter()
best = []
while order.is_active():
    for n in order.get_ready():
        ready.add(n)
        heapq.heappush(queue,n)
        if n in prefix:
            heapq.heappush(bykey[prefix[n]],n)
    choices = bykey[prefix[pack[0]]] if pack and pack[0] in prefix else []
    while choices and choices[0] not in ready:
        heapq.heappop(choices)
    if choices and len(pack)<16:
        n = heapq.heappop(choices)
        f,key,z = prefix[n]
        saved[f] += z*cost[n]//raw[n]
        freq[f] += 1
    else:
        while queue[0] not in ready:
            heapq.heappop(queue)
        n = heapq.heappop(queue)
        pack = []
        best.append(pack)
    pack.append(n)
    ready.remove(n)
    order.done(n)
print('scheduled',sum(saved.values()),sum(freq.values()),sum(len(q)>1 for q in best))
print([(f,saved[f]) for f,_ in budget.most_common(10)])
print(max(best,key=lambda q:sum(prefix[n][2]*cost[n]//raw[n] for n in q[1:])))

base = 'Uniform2752FinalPProductStepsR'
def text(i):
    return (p/'hand-src'/(base+i+'.lean')).read_text()
def body(i):
    return text(i).split('theorem mix_foldl_val_gen',1)[1].split('\nend ',1)[0]
assert body('7')==body('7N')
assert not re.search(r'retained_sector_step_le|RankStepHolds|\bFact\b',body('7'))
assert {base+'7N',base+'8'} <= graph[base+'8N']
assert base+'7' in graph[base+'8']
assert [n for n,ds in graph.items() if base+'7N' in ds]==[base+'8N']
print('R7N',raw[base+'7N'],cost[base+'7N'])
