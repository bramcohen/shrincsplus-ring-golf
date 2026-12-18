from pathlib import Path
p=Path('/tmp/primaryStates/checkjoint')
lines={}
reuse=set()
for label in ('share5','united'):
 for line in (p/(label+'.out')).read_text().splitlines():
  if len(line.split())==4:
   n,u,x,y=map(int,line.split())
   lines[n,u]=line
 for line in (p/(label+'.log')).read_text().splitlines():
  if line.startswith('reuse '):reuse.add(tuple(map(int,line.split()[1:])))
(p/'both.out').write_text(''.join(lines[k]+'\n' for k in sorted(lines)))
import sys
sys.argv=[sys.argv[0],str(p/'both.out')]
code=Path('/tmp/primaryStates/check5.py').read_text()
exec(code[:code.index('reuse={')]+code[code.index('assert all(x==old'):])
print('remaining',sorted(set(old)-lines.keys())[:3], 'worst', sorted(diff)[:3])
