"""Compare the additional low cut on #623 with the simultaneous closing cuts."""
from fractions import Fraction as Q
from pathlib import Path
import json
import sys

# The graph file maps module to [raw bytes, local and external imports].
# The optional sizes file maps module to R4 bytes.
graph = json.loads(Path(sys.argv[1]).read_text())
raw = {m:x[0] for m,x in graph.items()}
r4 = json.loads(Path(sys.argv[2]).read_text())["src"] if len(sys.argv)>2 else None
if r4 is not None:
    assert sum(r4.values()) == 53402544
roots = '''
Uniform2752CertificateReduced Images2752 Uniform2752CertificatePrice
Uniform2752RetainedFrontWalkFast Uniform2752RetainedFrontUnivMenuAll
Uniform2752RetainedFrontMenuBridge Uniform2752FrontSplit'''.split()
blocked = '''
Uniform2752HeavyInputs2752 Uniform2752LatePort SourceLowBridge2752
SourceLowLoad06_2752 SourceLowLoad10_2752 SourceLowLoad20_2752
Uniform2752FinalPProductRankSlicesAll Uniform2752FinalPProductScalarAllV2
Uniform2752S1bCheckFast Uniform2754OutsideTripleOwnerKeepTotal
Uniform2752ChainWarmFour Uniform2754ChainRadiusProofJointShiftDeck'''.split()
walk = ['SignLogOwnerComplete2752','Uniform2752CertificateOwnerWalk']
joint = 'Uniform2752CertificateJoint'
natural = 'Uniform2752LocalFourNatural'
receipt = 'Uniform2752Receipt'
post = 'Uniform2754ChainRimPostLagLoad'
out = {joint,natural,receipt,post}
back = '''
Uniform2754PairedLowComplete Uniform2752ScreenedCore Uniform2752WindowBudget
Uniform2754OutsideTripleEdgePrice Alias29Balance Uniform2752LargeFirstRow
Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveUpperRef
Uniform2752MarkedEarly Uniform2754OutsideTripleInteriorCell'''.split()


def reach(cut,extra):
    todo=roots+extra
    assert (set(todo)|cut)<=graph.keys()
    seen=set()
    while todo:
        m=todo.pop()
        if m in cut or m in seen or m not in graph:
            continue
        seen.add(m)
        todo.extend(graph[m][1])
    return seen


def count(body,mods):
    return sum(body.get(m,0) for m in mods)


def compare(signer,remove,restore):
    base=set(blocked+signer)
    old=reach(base,[])
    new=reach(base|remove,restore)
    a,b=old-new,new-old
    print('remove and return',len(a),count(raw,a),len(b),count(raw,b))
    if r4 is not None:
        x,y=count(r4,a),count(r4,b)
        print('R4',x,y)
        ratio=Q(39659039,53402544)
        for pct,cost in [(60,800000),(75,600000),(90,400000)]:
            print(pct,cost,int((Q(pct,100)*x-y)*ratio)-cost)


for scenario in [[],walk]:
    print('signer cut',bool(scenario))
    compare(scenario,out,back)
    for m in [joint,natural,receipt]:
        print('keep',m)
        compare(scenario,out-{m},back)
    print('keep guide')
    compare(scenario,out,back+['Uniform2754OrdinaryHistoryProbePickGuide'])

for m in ['Uniform2754ChainRimLedger','Uniform2752LocalFourJoint','Uniform2752InteriorJointLedger']:
    print('restore',m)
    compare(walk,out,back+[m])
base = blocked.copy()
for live in [[base[0],base[8]],[base[1]],[base[0],base[1],base[8]]]:
    print('existing supplier',live)
    blocked = [m for m in base if m not in live]
    compare(walk,out,back)
T=2**20
for total in [Q(1136123,1000)*T+2530580843,Q(3567623,1000)*T]:
    print('ticks',int(total),[int(total)-j for j in (2132570680,2224525675,2530580843)])
