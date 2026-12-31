"""Price the two alternative reader roots after ResidualImports."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    data = runpy.run_path(str(Path(__file__).with_name('ResidualImports2752.py')))
g, role, cost = (data[k] for k in ('g', 'role', 'cost'))
before = data['reach']()
m = data
while 'roots' not in m:
    m = m['model']
roots = set(m['roots'])

def closure(selected):
    seen = set(selected)
    todo = list(seen)
    while todo:
        new = (g[todo.pop()] & before) - seen
        seen.update(new)
        todo.extend(new)
    return seen

assert closure(roots) == before
catalog, order, genuine = ['ReaderInstalled'+k+'2752'
                           for k in ('CatalogGrid','OfferOrder','Genuine')]
assert {catalog, order} <= roots and genuine in before
for cut, add in [({catalog},set()),({order},set()),({catalog,order},set()),
                 ({catalog,order},{genuine})]:
    after = closure((roots - cut) | add)
    lost = before - after
    assert all(x.startswith('ReaderInstalled') and role[x] in ('machine','reduction')
               for x in lost)
    assert not any(g[x] & lost for x in after)
    print(len(lost), *(sum(cost[x] for x in lost if role[x] == r)
                        for r in ('machine','reduction')), sum(cost[x] for x in lost))
for x in sorted(lost):
    print(x, role[x], cost[x])

# Optional producer overlay. Only read headers of the changed sources.
import sys
import subprocess
if '--producer' in sys.argv:
    def git(*args):
        return subprocess.check_output(['git',*args],text=True)
    base = '5ea4461d9b9e88cd4ceae32ff2296488f693dd3e'
    tip = '2021458f81aafe8843468d455db0bf78b5b793b3'
    extended = '--comparisons' in sys.argv
    if extended:
        tip = '4bd0292a0b358d2ffd50306a996db38a8ad262ae'
    assert git('merge-base',base,tip).strip() == base
    assert not git('diff',tip,'--','tools/build.py')
    header = runpy.run_path('tools/build.py')['header_imports']
    changed = git('diff','--name-only','--no-renames',base,tip,'--','src')
    edits = {p[4:-5].replace('/','.'):p for p in changed.splitlines() if p.endswith('.lean')}
    assert len(edits) == (219 if extended else 206) and not lost.intersection(edits)
    boundary = set()
    new_bytes = 0
    for x,p in sorted(edits.items()):
        text = git('show',tip+':'+p)
        boundary.update(header(text))
        if x not in before:
            new_bytes += len(text.encode())
    boundary.difference_update(edits)
    assert boundary <= after
    print('edits',len(edits),len(before.intersection(edits)),len(edits.keys()-before),new_bytes)
    print('boundary',len(boundary),len(boundary & lost))
    print('other charged names',len((edits.keys()-before) & set(cost)))
    if extended:
        extra = git('show','48f281f1c:src/Uniform2752NonceSameLayer.lean')
        assert set(header(extra)) == {'ReaderInstalledRunGrid2752'} <= after
        assert 'Uniform2752NonceSameLayer' not in before | set(edits)
        assert len(extra.encode()) == 3379
