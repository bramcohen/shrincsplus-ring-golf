"""Keep signer bundle boundaries fixed while bypassing 58 sources."""
from functools import cache
from hashlib import sha256
from pathlib import Path
import runpy
import subprocess
import sys

data = runpy.run_path(str(Path(__file__).with_name('OwnerReach2752.py')))
src, sizes, redirect, imports = (data[k] for k in ('source','sizes','redirect','header_imports'))
skip = set(subprocess.check_output(['git','show','090ff7f46:docs/reduction/scripts/SignerBypass2752.txt'],
                                   text=True).split())
assert len(skip)==58 and skip <= data['groups']['O']
window = Path(sys.argv[2]).read_bytes()
assert sha256(window).hexdigest()=='6a73152d19401fac81cf8dbbd7ab89f7e227bf616146ee553b949c0f8d312359'
slots = {}
for line in window.decode().splitlines():
    key,*members = line.split()
    slots.update(dict.fromkeys(members,key))
assert len(slots)==8695
raw = {m:imports(t) for m,t in src.items()}
deps = {m:{redirect.get(d,d) for d in ds} for m,ds in raw.items()}
seen, order = set(), []


def visit(m):
    if m not in deps or m in seen:
        return
    seen.add(m)
    for d in sorted(deps[m]):
        visit(d)
    order.append(m)


for m in ('SignLogOwnerComplete2752','SignCallFloor2752','SignLogBootComplete2752',
          'SignLogCapLocalWitness2752'):
    visit(m)
rank = {m:i for i,m in enumerate(order)}
assert seen==src.keys()
assert all(rank[d]<rank[m] for m in deps for d in deps[m] if d in rank)
groups = []
for m in order:
    if not groups or len(groups[-1])>=20 or sum(sizes[d] for d in groups[-1])+sizes[m]>131072:
        groups.append([])
    groups[-1].append(m)
assert len(groups)==117
names = {m:f'W{i:03}' for i,g in enumerate(groups) for m in g}
layout = ''.join(f'W{i:03}\t'+' '.join(g)+'\n' for i,g in enumerate(groups))
print('order',sha256(layout.encode()).hexdigest())
assert sha256(layout.encode()).hexdigest()=="de5afe7718468d6440280763fea42531db5e17733a00855ca9300b0488194315"


@cache
def frontier(d):
    if d not in skip:
        return {d}
    return set().union(*(frontier(i) for i in deps[d]))


def cost(ds):
    return sum(len(f'import {d}\n'.encode()) for d in ds)


def price(remove):
    keep = seen-remove
    def edges(m):
        if not remove:
            return deps[m]
        return set().union(*(frontier(d) for d in deps[m]))
    assert all(rank[d]<rank[m] for m in keep for d in edges(m) if d in rank)
    assert all(not (edges(m)&remove) for m in keep)
    bundles = [{m for m in g if m in keep} for g in groups]
    old = sum(cost(raw[m]) for m in keep)
    new = 0
    for i,g in enumerate(bundles):
        req = {names.get(d,slots.get(d,d)) for m in g for d in edges(m)}-{f'W{i:03}'}
        assert all(not d.startswith('W') or int(d[1:])<i for d in req)
        new += cost(req)
    delta = sum(cost(edges(m))-cost(deps[m]) for m in keep)
    saving = old+delta-new-12*len(keep)
    print('live',len(keep),sum(bool(g) for g in bundles),'imports',old,delta,new,'net',saving)
    print('total',sum(sizes[m] for m in keep)+delta-saving)
    return saving


assert price(set())==70406
assert price(skip)==69465
