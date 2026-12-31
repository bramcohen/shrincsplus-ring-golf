"""Compare the FullRoute paper reserve with the refreshed proof stages by stable ID."""
from collections import Counter
import re
import subprocess

def read(rev):
    text = subprocess.check_output(['git','show',rev+':docs/reduction/StepCensus2752.md'],text=True)
    rows = {}
    for line in text.splitlines():
        r = line.strip('| ').split(' | ')
        if len(r)<8 or not re.fullmatch(r'\d+(?:\.\d+)*',r[0]):
            continue
        m = re.search(r' · FS (\S+) (\d+) B /',r[7])
        if m:
            assert r[0] not in rows
            rows[r[0]] = int(r[3]),int(m[2]),m[1].startswith('Z')
    return rows

base = read('d36296ba6be5f047c924bc1e45b2aab759bc0c63')
later = read('5d0481bd9b8bf9ae8bff49a4ed9428f842b9ed48')
assert base.keys()==later.keys()
counts, price, moved = Counter(), Counter(), Counter()
families, sizes = Counter(), Counter()
for k,(stage,z,excluded) in base.items():
    new,charge,skip = later[k]
    assert (z,excluded)==(charge,skip)
    if stage!=4:
        assert new!=4
        continue
    counts[new,skip]+=1
    if skip:
        continue
    section=int(k.split('.')[0])
    if new==6:
        moved[section]+=z
        continue
    assert new==4
    price[section]+=z
    prefix='.'.join(k.split('.')[:4])
    families[prefix]+=z
    sizes[prefix]+=1
assert counts=={(4,True):625,(4,False):2098,(6,False):22}
assert sum(price.values())+sum(moved.values())==2762287
print('stage 4',sum(price.values()),'promoted',sum(moved.values()))
for section in sorted(price):
    print(section,price[section],moved[section])
for k,v in families.most_common(10):
    print(k,sizes[k],v)
print('other projected',32361423-sum(price.values())-sum(moved.values()))
