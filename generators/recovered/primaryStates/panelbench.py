import json,hashlib,statistics
from pathlib import Path
from collections import defaultdict
a=defaultdict(list)
for path in ['alias29_lean.jsonl','../leanmetrics/runs.jsonl']:
 for line in open(path):
  if 'SmallPanelProd' not in line and 'Uniform2753Panel' not in line:continue
  r=json.loads(line)
  if r.get('exit')!=0 or r.get('guard_hit'):continue
  p=Path(r['source']).name
  if not Path(p).exists() or hashlib.sha256(Path(p).read_bytes()).hexdigest()!=r['sha256']:continue
  a[p].append((r['wall_s'],r['user_s']+r['sys_s'],r['peak_rss_bytes']/2**30))
for k in ['Uniform2754SmallPanelProd%d_%d_0.lean'%(q,u) for q in (9,10) for u in (16,32,64)]+['Uniform2753PanelPilot.lean','Uniform2753PanelGrouped.lean']:
 print(k,len(a[k]),a[k][-1:])
