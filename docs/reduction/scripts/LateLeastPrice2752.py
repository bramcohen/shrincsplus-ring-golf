"""Read RT-14b per-module R1 body byte counts exported at load_stage_sources."""
from fractions import Fraction as Q
from pathlib import Path
import json
import re
import sys

parts = [
    (r'LateDirectFrames[0-9]+',22),
    (r'LateDirectTables',1),
    (r'Uniform2754LateWeightedShareR[0-9]+K[0-9]+N[0-9]+',50),
    (r'Uniform2754ChainLateProofDpSharedCheck[0-9]+K[0-9]+',24),
    (r'Uniform2754ChainLateProofDpSharedRows',1),
]
body = json.loads(Path(sys.argv[1]).read_text())
sizes = []
for pattern,count in parts:
    entries = [b for m,b in body.items() if re.fullmatch(pattern,m)]
    assert len(entries) == count
    sizes.append(sum(entries))
print('R1 bodies',sizes,sum(sizes))
ratio = Q(42286924,45097338)
print('Packed gross',int(sum(sizes)*ratio))
for name, amount in [('frame',sizes[0]),('frame and bank',sum(sizes[:2])),('all',sum(sizes))]:
    print(name,'gross',int(amount*ratio))
for plans,steps,ticks in [(50,1762,89133172),(40,1428,118059891),(32,1152,175253352),(24,876,725953992)]:
    change = Q(ticks-89609654,2**20)
    late = Q(723609753+384789314+ticks,2**20)
    assert (late <= 1440) == (plans!=24)
    saved = (50-plans)*220 + (1762-steps)*38
    net = int(sum(sizes)*ratio)-600000+saved
    print(plans,'packed low/mid/high',net-200000,net,net+200000,
          'vs original projection',float(change),'L',float(late),'wrapper delta',saved)
