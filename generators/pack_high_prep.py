from pathlib import Path
import sys,contextlib
path=Path(sys.argv[1]);path.mkdir(exist_ok=True)
s=Path('offblock_normalize.py').read_text()
exec(s[s.index("s=Path('d03_split"):s.index('with rank.open')])
with (path/'ordinary.dat').open('w')as out:
 for i,start in [(0,4),(1,3),(1,2),(1,1),(2,0)]:
  spec=seq[i];r=sum(spec[2])
  for flag in range(2):
   for mask in range(0,16 if flag else 1,1<<start):
    for end in range(2):
     terms=signed(spec,start,2*flag,mask>>1|end<<3,mask)
     print(len(terms),r,file=out)
     for a in terms:print(*a,file=out)
p=Path('pair_second_prefix.py').read_text()
exec(p[p.index(" p=Path('offblock_rank"):p.index(" s=Path('offblock_advanced")].replace('\n ','\n').lstrip().replace('[(1,3)','[(0,4),(1,3)'))
from unified_small import g
with (path/'rates.dat').open('w')as f:
 for u in (16,32,64):
  for t in range(1,29):print(g(u,t),file=f)
raw=Path('offblock_advanced.cpp').read_text()
s=raw[raw.index('void step('):raw.index(' int n;cin>>n;\n while(n--')].replace('block=1;block<=4','block=0;block<=4').replace('block<12','block<5').replace('b<12','b<5').replace('<=25','<=28').replace('offblock_rank.dat','rank.dat')
s=s.replace('],M[4][2][52360][27],hold[376992][27];','];')
s=s.replace('void tables(){','void tables(){ifstream cin("ordinary.dat");')
(path/'pack_high_k.inc').write_text(s+'\n}\n')
from multi_deep_top import law
with (path/'top.in').open('w')as f:
 for t in range(2,5):
  for c in range(29):print(*law(t)[c,:c+1],file=f)
 for u in (16,32,64):print(*(g(u,t)for t in range(2,5)),file=f)
