"""Find a topological order with adjacent equal initial scope commands."""
from pathlib import Path
import re
import runpy
from hashlib import sha256

data = runpy.run_path(str(Path(__file__).with_name('OwnerReach2752.py')))
edges, sizes, source = (data[k] for k in ('edges','sizes','source'))


def prefix(text):
    lines = []
    for line in text.splitlines(keepends=True):
        if not line.strip() or line.startswith(('import ', '--')):
            continue
        if line.startswith('/-') and line.count('/-')==1 and line.rstrip().endswith('-/'):
            continue
        if not re.fullmatch(r'(?:open |set_option |namespace |noncomputable section)[\w .()]+\n?',line):
            break
        if line.rstrip().endswith((' in', ' where', ' hiding', ' renaming')) or line.count('(')!=line.count(')'):
            break
        if line.startswith('open ') and not any(l.startswith('namespace ') for l in lines):
            break
        lines.append(line)
    return lines


headers = {m:prefix(t) for m,t in source.items()}


def price(a,b):
    p = []
    for x,y in zip(headers[a],headers[b]):
        if x != y:
            break
        p.append(x)
    if not any(l.startswith('namespace ') for l in p):
        return 0
    return max(0,sum(len(l.encode()) for l in p)-24)


def schedule():
    pending = {m:set(v) for m,v in edges.items()}
    uses = {m:[] for m in edges}
    for m,v in edges.items():
        for dep in v:
            uses[dep].append(m)
    ready = {m for m,v in pending.items() if not v}
    order = []
    while ready:
        last = order[-1] if order else None
        best = min(ready,key=lambda m:(-price(last,m) if last else 0,headers[m],m))
        order.append(best)
        ready.remove(best)
        for m in uses[best]:
            pending[m].remove(best)
            if not pending[m]:
                ready.add(m)
    ix = {m:i for i,m in enumerate(order)}
    assert len(ix)==len(edges) and all(ix[d]<ix[m] for m in edges for d in edges[m])
    return order


order = schedule()
print('order',sha256(('\n'.join(order)+'\n').encode()).hexdigest())
for n in (8,12,16,20):
    costs = [price(order[i-1],m) for i,m in enumerate(order) if i%n]
    blocks = [order[i:i+n] for i in range(0,len(order),n)]
    print(n,len(blocks),max(sum(sizes[m] for m in block) for block in blocks),
          sum(c>0 for c in costs),sum(costs))
pointers = [l for text in source.values() for l in text.splitlines(True)
            if re.fullmatch(r'/-! See [A-Za-z0-9_]+\.md\. -/\n',l)]
print('pointers',len(pointers),sum(len(l.encode()) for l in pointers))
