"""Check theorem-body references beyond the first seven rewire names."""
from pathlib import Path
from hashlib import sha256
import re,sys,subprocess
a,b=map(lambda p:Path(p).read_bytes(),sys.argv[1:])
assert sha256(a).hexdigest()=='430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
assert sha256(b).hexdigest()=='065040fa2ecd05390cbcabec89b58899ffa5f24e4ca6aaf07621317425c8ebd2'
sizes={m:int(n) for m,n,_ in (s.split('\t') for s in a.decode().splitlines()[1:])}
live={m for s in b.decode().splitlines() for m in s.split('\t')[-1].split()}
tags='6_16 7_16 8_16 9_32 10_32 11_32 26_32'.split()
for label in ['ScalarAllV2']+['RootCostV'+s for s in ['2','2N','3','3N','4','4N','5N']]:
    m='Uniform2752FinalPProduct'+label
    raw=subprocess.check_output(['git','show','6263f64d0:src/'+m+'.lean'])
    assert m in live and len(raw)==sizes[m]
    lines=raw.decode().split('namespace Uniform2754.ChainDetailed.Product',1)[1].splitlines()
    hits={}
    for tag in tags:
        rx=re.compile(r'(?:Cell'+tag+r'\.|(?:rootCostV_|cellScalar_ok_|quota|G)'+tag+r'\b)')
        occ=[s.strip() for s in lines if not s.startswith('#') and rx.search(s)]
        if occ:
            hits[tag]=len(occ)
    assert hits
    print(label,hits)
