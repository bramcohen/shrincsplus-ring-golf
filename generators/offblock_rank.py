"""Preserve both parts of the block containing the first deeper failure."""
from pathlib import Path
import sys
s=Path('d03_split.py').read_text()
exec(s[s.index('p=Path('):s.index('exec(p.split(')])
# A synthetic full center that starts after the failed coordinate.
p=p.replace('def signed(spec,start,boost,free,mask):','def signed(spec,start,boost,free,mask,failed):')
p=p.replace('if extra:v=np.column_stack([v]+extra)', 'new=np.array(live(failed+1)).T*np.array([1,2**(failed+1)])\n v=np.column_stack([v]+extra+[new])')
exec(p.split('def run():')[0])
seq,h=specs('Uniform12')
for block,start in [(1,3),(1,2),(1,1),(2,0)]:
 spec=seq[block];r=sum(spec[2])
 for fail in (2,1,0):
  for mask in range(0,16,1<<start):
   if mask&(2<<fail):continue
   for out in range(2):
    d=(mask>>1)|(out<<3)|(1<<fail)
    terms=signed(spec,start,2,d,mask,fail)
    print(len(terms),r)
    for t in terms:print(*t)
