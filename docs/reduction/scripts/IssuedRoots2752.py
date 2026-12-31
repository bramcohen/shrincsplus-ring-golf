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
