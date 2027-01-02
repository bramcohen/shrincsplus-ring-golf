"""Bound incremental profile weight available in the retained Product donors."""
from collections import Counter
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
import csv,re,sys

def frozen(path,digest):
    raw=Path(path).read_bytes()
    assert sha256(raw).hexdigest()==digest
    return raw.decode().splitlines()

costs=frozen(sys.argv[1],'cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8')
peaks=frozen(sys.argv[2],'c8b860633c9b304e58c6a38ea37edcb52a29f21e7620539a8ab81c0149757fda')
rss={m:max(map(int,rest)) for m,*rest in map(str.split,peaks)}
price=Counter()
keys=Counter()
for row in csv.DictReader(costs,delimiter='\t'):
    if row['retained']!='1':
        continue
    m=row['module']
    name=m.removeprefix('Uniform2752FinalPProduct')
    if re.search(r'Cell\d',name):
        if 'Step' in name:
            continue
        group=re.sub(r'Cell\d+_\d+','Cell',name)
    elif name.startswith('ScalarCells'):
        if name.endswith('E'):
            continue
        assert rss[m]>10**10
        print(name,rss[m],row['cpu'])
        group='large'
    elif name.startswith('FullLowShape'):
        continue
    elif name.startswith('GBankQ'):
        group='GBank'
    elif name=='FullLowDefs':
        group=name
    else:
        group='other'
    price[group]+=D(row['cpu'])
    keys[group]+=1
print(sorted((g,keys[g],str(v)) for g,v in price.items()))
assert price['CellData']+price['CellDefs']==D('1914.59')
rest=D('1974.12')*price['CellData']/D('1914.59')
for group in ['GBank','other','FullLowDefs']:
    rest+=price[group]
    print(group,round(rest,6),[round(rest-D(t),6) for t in ['1145.018923','1220.018923']])
