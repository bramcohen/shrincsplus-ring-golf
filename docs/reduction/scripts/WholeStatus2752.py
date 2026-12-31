"""Audit status flags for the capsplit3 timing inputs, without running Lean."""
from pathlib import Path
from hashlib import sha256
import csv,re,sys
from collections import Counter
root=Path(sys.argv[1])
logs=root/'buildq/builds/P-20261230T032701-primary-capsplit3'
def rows(p,h):
    data=p.read_bytes()
    assert sha256(data).hexdigest()==h
    return csv.DictReader(data.decode().splitlines(),delimiter='\t')
cost={r[0]:r[-1] for r in (x.split('\t') for x in (root/'reports/capsplit3_costs.tsv').read_text().splitlines())}
assert sha256((root/'reports/capsplit3_costs.tsv').read_bytes()).hexdigest()=='f8a9932d62161e919d8fd20cc582fcf2b0db05db234c7da79ec6685da8837c11'
def audit(m):
    data=(logs/(m+'.log')).read_bytes()
    peak=int(re.findall(rb'(\d+)\s+maximum resident set size',data)[-1])
    timing=re.findall(rb'([\d.]+) real\s+([\d.]+) user\s+([\d.]+) sys',data)[-1]
    return (logs/(m+'.olean')).exists(),b'terminated abnormally' in data,b'memory_exception' in data,peak,*[round(float(x)*100) for x in timing]
obs={}
out=[]
for row in rows(Path(sys.argv[2]),'cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8'):
    m=row['module']
    a=obs[m]=audit(m)
    if row['retained']=='1' and (not a[0] or a[1] or a[2]):print('suspect',m,cost[m],a)
    if row['retained']=='0' and cost[m]=='False':print('excluded',m,a)
    out.append((m,row['retained'],cost[m],*a))
print(Counter((r[1],r[2],*r[3:6]) for r in out))
print('digest',sha256(''.join(' '.join(map(str,r))+'\n' for r in sorted(out)).encode()).hexdigest())
failed=[]
for m in sorted(cost.keys()-{'module'}):
    data=(logs/(m+'.log')).read_bytes()
    bad=any(marker in data for marker in (b'terminated abnormally',b'memory_exception',b'error:',b'error('))
    if cost[m]=='True' and (bad or not (logs/(m+'.olean')).exists()):failed.append(m)
print('all flags',Counter(cost[m] for m in cost if m!='module'),len(failed),failed[:12])
def summarize(names):
    c=sum(obs[m][-1]+obs[m][-2] for m in names)
    r=sum(obs[m][-3] for m in names)
    print(len(names),c,r,c/r,max(obs[m][3] for m in names))
success={r[0] for r in out if r[1]=='1' and r[3] and not (r[4] or r[5])}
summarize(success)
summarize({m for m in success if obs[m][3]>10*2**30})
summarize({m for m in success if obs[m][3]>13*2**30})
print('max ratio',max((v[-1]+v[-2])/v[-3] for m,v in obs.items() if m in success))
