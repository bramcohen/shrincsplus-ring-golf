"""Price external release-accounting rows separately from Lean suppliers."""
from decimal import Decimal as D
import re,subprocess

census=subprocess.check_output(['git','show','2b56c6e2c:docs/reduction/StepCensus2752.md']).decode()
rows=[[x.strip() for x in l.split('|')[1:-1]] for l in census.splitlines() if re.match(r'^\| [1-9](\.| )',l)]
total=[]
for prefix in ('5.10','5.11','5.12','7.10.1','7.10.2','7.10.3'):
    matches=[]
    for r in rows:
        if r[0]!=prefix and not r[0].startswith(prefix+'.'):
            continue
        if r[3]=='2':
            continue
        assert r[3]=='4'
        tag=re.search(r'FS (G-Wire|R-Cert)×[\d.]+ (\d+) B / ([\d.]+) s',r[7])
        assert tag and tag[1]==('G-Wire' if prefix.startswith('5') else 'R-Cert')
        matches.append((r[0],int(tag[2]),D(tag[3])))
    print(prefix,len(matches),sum(b for _,b,_ in matches),sum(t for _,_,t in matches))
    total.extend(matches)
assert len(total)==39
b=sum(b for _,b,_ in total)
t=sum(t for _,_,t in total)
print(b,t, D('.70')*t,D('.30')*t)
