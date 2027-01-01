"""Recompute two more signer cuts after the two import frontiers."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name("SignerFrontier2752.py")))
g, reach, cost, role = (model[k] for k in ("g", "reach", "cost", "role"))
owner = """
LeafAllOutsideSpanLow LeafAllReturnedSpanLow SignHeadRoute SignHeadTopInputs
SignLogA5OwnerDone2752 SignLogCapChoices2752 SignLogCapRetain2752 SignLogFloorBoot2752
SignLogHeapRootMatchCost2752 SignLogIndexedCover2752 SignLogIndexedFirst2752
SignLogOwnerTableStep2752 SignLogOwnerTyped2752 SignLogRetainedBankEdge2752
SignLogRetainedBankFuel2752 SignLogRetainedBankRetry2752 SignLogRetainedBankStopped2752
SignLogRetainedIndexed2752 SignLogRingPaidSearch2752 SignLogRingReadStart2752
SignLogRingSearch2752 SignLogSavedHT22752 SignLogStartupBanks2752 SignRingEarlier
"""
child = """
SignLogCapChildBankArrival2752 SignLogCapChildCountArrival2752 SignLogCapChildCutArrival2752
SignLogCapChildDrawHeld2752 SignLogCapChildReloadHeld2752 SignLogCapChildSuspend2752
"""

def replace(block):
    skip = set(block.split())
    before = reach()
    assert skip <= before and all(role[x] == 'machine' for x in skip)
    def extend(name):
        return set().union(*(extend(x) if x in skip else {x} for x in g[name]))
    edits = 0
    delta = 0
    for client in sorted(before - skip):
        old = g[client] & skip
        if not old:
            continue
        new = extend(client) - g[client]
        g[client].difference_update(old)
        g[client].update(new)
        assert client not in new and not new & skip
        print(client, *sorted(old), '=>', *sorted(new))
        edits += 1
        delta += sum(len(n)+8 for n in new) - sum(len(n)+8 for n in old)
    assert reach() == before - skip
    print(len(skip), edits, sum(cost[x] for x in skip), delta)

replace(owner)
replace(child)
