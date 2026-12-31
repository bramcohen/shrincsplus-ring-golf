"""Replay the HighSource and history import changes after FoldImports."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import runpy

with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('FoldImports2752.py')))
g, reach, cost, role = (model[k] for k in ('g', 'reach', 'cost', 'role'))
# Both replacement suppliers are already roots in the frozen inventory.
initial = reach()
for client, old, new in [
    ('HighSourceRollingShortEnd','HighSourceRollingSparseBook','HighSourceEncodedSparseBook'),
    ('HighSourceOrbitArchive','HighSourceRollingArchive','HighSourceEncodedArchive'),
    ('OutsideTripleExceptionBind','OutsideTripleExceptionTable','OutsideStoredExceptionTable'),
]:
    edges = g['Uniform2754'+client]
    edges.remove('Uniform2754'+old)
    edges.add('Uniform2754'+new)
assert reach() == initial
groups = {}
groups["HighSource"] = """
Cones EndCap FirstCost FrontTime Numeric OrbitConditional OrbitContactBook
OrbitDualRim OrbitEstimate OrbitHybrid OrbitInnerDirection OrbitInvoice
OrbitNested OrbitObserved OrbitRankEdge OrderedRoles Prior Reduced
RollingEndpoint RollingPhysical RollingRim RollingShortEnd Survivor
""".split()
groups["OrdinaryHistory"] = """
ArrivalWhole PremiumExit PremiumRoll PremiumSweep PremiumWhole ProbeCount
ProbeExact ProbeOrderedPrefix ProbeOwnerAllDraws ProbeOwnerFull
ProbePickAdjBoost ProbePickAdjEarlyPool ProbePickAdjExtension
ProbePickAdjReleaseBound ProbePickAdjStart ProbePickAdjTierBound ProbePickBridge
ProbePickHomogeneous ProbePickNetGrouped ProbePortfolio ProbeSeamCharge
ProbeTreeContract ProbeTreeCost ProbeTreePhysicalPrice
""".split()
groups["OutsideTriple"] = """
Admission DepleteLocal ExceptionAny ExceptionBind ExceptionLoad ExceptionRight
ExceptionSeveral ExceptionSkip ExceptionSynthetic ExceptionTagged ExceptionUnion
ExceptionVisit Finish FiveOffers FivePins Join LoadBandBlocked LoadBandPhysical
LoadBandRelease LoadBandSynthetic LoadBandTiers MajorSpread MandatoryAdjacent
OverlapMarker OverlapMarkerGap OverlapMarkerLocal OverlapPost OverlapPostLocal
OverlapPostRate OwnerMark TierCost Unified
""".split()

def expand(x):
    return set().union(*(expand(y) if y in skip else {y} for y in g[x]))

edits = {}
for family, names in groups.items():
    skip = {'Uniform2754'+family+n for n in names}
    before = reach()
    assert skip <= before and all(role[x]=='count' for x in skip)
    extra = 0
    count = 0
    for x in sorted(before - skip):
        old = g[x] & skip
        if not old:
            continue
        new = expand(x) - g[x]
        assert x not in edits and x not in new and new
        edits[x] = sorted(old), sorted(new)
        g[x].difference_update(old)
        g[x].update(new)
        extra += sum(len(n)+8 for n in new)-sum(len(n)+8 for n in old)
        print(x, *sorted(old), '=>', *sorted(new))
        count += 1
    assert reach() == before - skip
    gross = sum(cost[x] for x in skip)
    print(family, len(skip), count, gross, extra, gross-extra)
