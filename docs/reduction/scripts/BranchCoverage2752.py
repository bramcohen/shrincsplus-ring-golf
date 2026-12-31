"""Reconcile branch evidence against a frozen remote and module snapshot."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import re
import sys

p=Path(sys.argv[1])
pins="""
4870778c6bc1600c401e1577ac77031b199f8d26e467e844bbd7b116bc9e82d1  tips
adb47063333fee3245efd1e731861934667675936709fcdddcbe8ba4be1f95a6  tipindex
bd991904c67fbcca1894b86eca7dec0dddae6c7d23941996ab423631cf0dca79  mapping
fb48a117c2744aa0327fd5d74391f4ed143dcf8ab138b337b5a9532007b50eb9  all-commands
"""
for pin,name in map(str.split,pins.strip().splitlines()):
    assert sha256((p/name).read_bytes()).hexdigest()==pin

tips={b.removeprefix('refs/heads/'):h for h,b in map(str.split,open(p/'tips'))}
refs={b:ms for names,ms in map(json.loads,open(p/'tipindex')) for b in names}
assert tips.keys()==refs.keys() and len(refs)==3134
mods={k:ms for k,*ms in map(str.split,open(p/'mapping'))}
mods["2.3.3"] = ["ReaderPhysicalHit2752", "ReaderOwnerCache2752"]
source={n:b for n,k,b,z,hits in map(json.loads,open(p/'all-commands'))}
path=Path(__file__).resolve().parents[1]/'StepCensus2752.md'
stats=Counter()
allocation=Counter()
counts=Counter()
for line in path.read_text().splitlines():
    r=[x.strip() for x in re.split(r'(?<!\\)\|',line)[1:-1]]
    if len(r)<15 or r[-6]!='proof' or r[3] not in ('4','5'):
        continue
    k=r[0]
    b=r[-7]
    assert b and b!='—'
    counts[r[3]]+=1
    if int(k.split('.')[0])>=10:
        stats['resource']+=1
        continue
    ms=mods.get(k,[])
    if r[3]=='4':
        assert b.startswith('none')
        stats['zero' if ' · FS Z' in r[7] else 'unidentified']+=1
        allocation['support' if ms else 'none',' · FS Z' in r[7]]+=1
    elif b.startswith('family '):
        assert not ms
        stats['family']+=1
    elif b.startswith('recheck '):
        stats['main']+=1
    else:
        stats['pending']+=1
    pairs=re.findall(r'(main|bramcohen/[\w./-]+) ([0-9a-f]{10})',b)
    for name,h in pairs:
        assert tips[name].startswith(h),(k,name,h)
    for m in ms:
        assert any(refs[name].get(m)==source[m] for name,h in pairs),(k,b,m)
    if not ms and r[3]=='4':
        assert b=='none'
assert counts=={'4':2745,'5':1444}
assert stats==dict(resource=598,zero=40,unidentified=2120,family=62,main=144,pending=1225)
print(stats,allocation)
