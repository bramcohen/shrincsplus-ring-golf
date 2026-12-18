import json,re,os
from pathlib import Path
d={}
for l in Path('alias29_lean.jsonl').open():
 if 'ChainLateProof' not in l:continue
 r=json.loads(l)
 if r['exit']==0:d[Path(r['source']).stem.replace('Uniform2754ChainLateProof','')]=r
for names in [[k for k in d if re.fullmatch('H'+str(n)+'(Data|Rows[0-9]+)?',k)] for n in [10,11]]+[['Make','Append'],['Computed10'],['Computed11']]:
 a=[d[k] for k in names if k in d]
 if not a:continue
 print(names[0],len(a),'cpu',round(sum(t['user_s']+t['sys_s'] for t in a),2),'rss',round(max(t['peak_rss_bytes'] for t in a)/2**30,2),'bytes',sum(Path(t['source']).with_suffix('.lean').name and Path(Path(t['source']).name).stat().st_size for t in a))
