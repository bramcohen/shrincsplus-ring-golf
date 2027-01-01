"""Replay the remaining client import changes after OffsetImports."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('OffsetImports2752.py')))
g, reach, cost, role = (model[k] for k in ('g', 'reach', 'cost', 'role'))
skip = set("""
Alias29AdaptiveH Alias29AdaptivePrices Alias29Connect Alias29ContactsPairRankCharge
Alias29ContactsPairShifts Alias29PinEndReady EvaluatedFaultStable
EvaluatedPrefixFailure ExecutionChargeState FlowDirect FlowFinish
HT3LaunchFifthLoaded2752 HT3LaunchPair2752 KernelOrder Middle2049 NetFinish
RawRepresented ReaderSignal2752 RootPrefixAll RootSizeWeights StageFinish
TrioRelayPrice Uniform2752LargeSweepPair Uniform2752LocalLow Uniform2752MarkedCaps
Uniform2752PhysicalFour Uniform2752QuietCountMoment Uniform2752QuietMono
Uniform2752ReaderPopulation Uniform2752ReaderTagCoordinates Uniform2752TreeSites
Uniform2752WalkGuardWsumTotal Uniform2754BlockLiftComputed
Uniform2754BlockLiftPositive Uniform2754FinalCap Uniform2754FinalConditional
Uniform2754FinalForest Uniform2754FinalPCap Uniform2754IncompleteD1AnchorPlan
Uniform2754IncompleteD1MaskApply Uniform2754IncompleteD1QuietStep
Uniform2754IncompleteD1SelectedPrice Uniform2754IncompleteD1UpperScale
Uniform2754IncompleteSidePlaneRange Uniform2754LightJoinedTickets
Uniform2754LightRootFees Uniform2754LightSlotSource Uniform2754LightSourceChecks
Uniform2754ReplayForecast Uniform2754SmallDueTenBill Uniform2754SmallPinWhole
Uniform2754TransportBottomConditioned Uniform2754TransportBottomDriverMiddleIndexed
Uniform2754TransportBottomDriverPhysical
""".split())
def row(x):
    if role[x] != "count":
        return role[x]
    return "Gap" if x.startswith("Uniform2754IncompleteD") else "OtherFTS"

charges = {}
before = reach()
assert skip <= before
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
    charges[x] = sum(len(n)+8 for n in new)-sum(len(n)+8 for n in old)
    print(x, *sorted(old), '=>', *sorted(new))
assert reach() == before - skip
gross = sum(cost[x] for x in skip)
print(len(skip), len(edits), gross, extra, gross-extra)

for r in sorted({row(x) for x in skip | edits.keys()}):
    removed = sum(cost[x] for x in skip if row(x)==r)
    added = sum(v for x,v in charges.items() if row(x)==r)
    print(r, removed, added, removed-added)
