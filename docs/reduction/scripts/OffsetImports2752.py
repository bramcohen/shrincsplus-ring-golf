"""Replay the FinalP offset import changes after HistoryImports."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('HistoryImports2752.py')))
g, reach, cost, role = (model[k] for k in ('g', 'reach', 'cost', 'role'))
suffixes = """
CoreQuota DiagColumn JoinedOffset QuotaSum Top TopOffsetAPinned
TopOffsetAPinned5713 TopPoint36 TopPoint36Cells TopPoint36CellsTrue
TopPoint36CellsTrueLP TopPoint36Comparison TopPoint36Rows TopPoint36S
TopPoint36StoreLP TopPoint36StoreLPB TopPoint36StoreUAC WindowBoundOffset
WitnessOffsetAPinnedS WitnessOffsetAPinnedSTrue WitnessOffsetAPinnedSTrueLP
WitnessOffsetAPinnedTrue
"""
skip = {'Uniform2752FinalP'+x for x in suffixes.split()}
before = reach()
assert skip <= before and all(role[x]=='count' for x in skip)

def expand(x):
    return set().union(*(expand(y) if y in skip else {y} for y in g[x]))

edits = {}
extra = 0
for x in sorted(before - skip):
    old = g[x] & skip
    if not old:
        continue
    new = expand(x) - g[x]
    assert x not in new
    edits[x] = sorted(old), sorted(new)
    g[x].difference_update(old)
    g[x].update(new)
    extra += sum(len(n)+8 for n in new)-sum(len(n)+8 for n in old)
    print(x, *sorted(old), '=>', *sorted(new))
assert reach() == before - skip
gross = sum(cost[x] for x in skip)
print(len(skip), len(edits), gross, extra, gross-extra)
