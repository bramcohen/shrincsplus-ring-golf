"""Compare four disjoint source edits to the same post-cut allocation."""
from collections import defaultdict
from contextlib import redirect_stdout
from hashlib import sha1, sha256
from io import StringIO
from pathlib import Path
import json
import re
import runpy
import sys

p = Path(sys.argv[1])
with redirect_stdout(StringIO()):
    model = runpy.run_path(str(Path(__file__).with_name('ResidualMix2752.py')))
cost = model['cost']
pins = {n:b for n,k,b,z,hits in map(json.loads,open(p/'all-commands'))}
files = sorted((p/'trials').glob('*.lean'))
assert len(files)==36
assert sha256(b''.join(f.name.encode()+b'\0'+f.read_bytes() for f in files)).hexdigest()==(
    'd3d8e8661fda66cd26ed83065dd6942ee937a463410f889945d84e760a47df6b')
trial = {f.stem:f.read_bytes() for f in files}
families = defaultdict(set)
for n,data in trial.items():
    for dep in re.findall(r'^import (\S+)',data.decode(),re.M):
        assert dep in trial or dep in cost or dep=='Mathlib.Tactic.Eval',dep
    f, = [key for key,stem in [('LR','Low'),('IS','InteriorBand'),('ST','RetainedSelection'),('RS','FinalP')]
          if n.startswith('Uniform2752'+stem)]
    families[f].add(n)

def old(n):
    data = (p/'hand-src'/(n+'.lean')).read_bytes()
    assert sha1(b'blob %d\0'%len(data)+data).hexdigest()==pins[n]
    return data

gap = sum(cost.values())-2**25
for f in ('ST','LR','IS','RS'):
    new = families[f]
    prior = new & cost.keys()
    if f=='RS':
        prior.add('Uniform2752FinalPProductStepsR7N')
    original = sum(len(old(n)) for n in prior)
    current = sum(len(trial[n]) for n in new)
    before = sum(cost[n] for n in prior)
    count = lambda data:len(re.findall(rb'by\s+decide\s+\+kernel',data))
    a = sum(count(old(n)) for n in prior)
    b = sum(count(trial[n]) for n in new)
    assert a==b
    if f=='RS':
        # Preserve the residual allocation ratio on each surviving core file.
        target = sum(len(trial[n])*cost[n]//len(old(n)) for n in new)
    else:
        target = current
    gap -= before-target
    print(f,len(prior),len(new),original,current,before,target,before-target,a,gap)
print('remaining',gap)
