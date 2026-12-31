"""Reprice the Walk client after the earlier ticket import changes."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('PolynomialInputs2752.py')))
g, reach, cost, role = (model[k] for k in ('g', 'reach', 'cost', 'role'))
before = reach()
client = 'SourceWalkGrid2752'
old = 'Uniform2754LightLargeTickets'
new = 'Uniform2754LightJoinedSplit'
assert new in g[old]
assert {x for x in before if old in g[x]} == {client}
g[client].remove(old)
g[client].add(new)
after = reach()
assert after <= before and new in after
removed = before - after
for x in sorted(removed):
    print(x,role[x],cost[x])
for r in sorted({role[x] for x in removed}):
    print(r,sum(cost[x] for x in removed if role[x]==r))
print(len(removed),sum(cost[x] for x in removed),cost[client])
