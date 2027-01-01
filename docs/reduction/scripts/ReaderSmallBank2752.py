"""Reconcile the two unused guard loads with S11 and the WSR283 screen."""
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
import csv,sys,subprocess

def frozen(path,digest):
    raw=Path(path).read_bytes()
    assert sha256(raw).hexdigest()==digest
    return raw.decode().splitlines()

s=frozen(sys.argv[1],'430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13')
p=frozen(sys.argv[2],'cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8')
w=frozen(sys.argv[3],'065040fa2ecd05390cbcabec89b58899ffa5f24e4ca6aaf07621317425c8ebd2')
sizes={m:int(n) for m,n,_ in (s.split('\t') for s in s[1:])}
cost={r['module']:r for r in csv.DictReader(p,delimiter='\t') if r['retained']=='1'}
bundles={m:l.split('\t')[0] for l in w for m in l.split('\t')[-1].split()}
prefix='Uniform2752FinalPProduct'
for q in (7,8):
    assert not any(m.startswith(prefix+f'Cell{q}_16') for m in bundles)
    assert f'Uniform2752QuietCell{q}_16Bank' not in bundles
assert prefix+'RootCostV2' in bundles
raw=clipped=size=0
for q in (7,8):
    for tag in ('Defs','A','B'):
        name=prefix+f'GBankQ{q}'+tag
        text=subprocess.check_output(['git','show',f'6263f64d0:src/{name}.lean'])
        assert len(text)==sizes[name]
        row=cost[name]
        u,v=D(row['user']),D(row['sys'])
        assert u+v==D(row['cpu'])
        body=max(0,u-3)+max(0,v-D('6.40'))
        raw+=u+v
        clipped+=body
        size+=len(text)
        print(name,bundles[name],len(text),u+v,body)
print(size,raw,clipped)
