import hashlib,json,statistics,collections,pathlib
p=pathlib.Path
plan=json.load(open('/tmp/primaryStates/union.json'))
a=collections.defaultdict(list)
for f in ['alias29_lean.jsonl','../leanmetrics/runs.jsonl']:
 for line in open(f):
  r=json.loads(line)
  if r.get('exit')!=0 or r.get('guard_hit') or not r.get('user_s'):continue
  k=p(r['source']).stem
  if k not in plan['deps']:continue
  if r.get('args',[])[1:3]!=['-j','1']:continue
  a[k,r['sha256']].append((r['user_s']+r['sys_s'],r['wall_s']))
def get(k):
 f=p(k+'.lean')
 if not f.exists():return
 data=a[k,hashlib.sha256(f.read_bytes()).hexdigest()]
 if data:return tuple(statistics.median(v) for v in zip(*data))
rows={k:v for k in plan['deps'] if (v:=get(k))}
for name in ('','Uniform2754SmallPanelProd','Uniform2754ChainBinsB','Uniform2754PairedLowRun'):
 sel=[k for k in rows if k.startswith(name)]
 print(name,len(sel),sum(plan['est'][k][0] for k in sel)/3600,*[sum(rows[k][i] for k in sel)/3600 for i in (0,1)])
