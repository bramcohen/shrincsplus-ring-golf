"""Produce a temporary rank stream with one time shift on each arrival."""
import sys
from pathlib import Path
rank=Path(sys.argv[1])
path=Path(sys.argv[2])
s=Path('d03_split.py').read_text()
exec(s[s.index('p=Path('):s.index('exec(p.split(')])
assert p.count('+a*2**(j+1)')==1
p=p.replace('+a*2**(j+1)','+a')
exec(p.split('def run():')[0])
seq,_=specs('Uniform12')
with rank.open()as f,(path/'fixed.in').open('w')as out:
 for _ in range(36):out.write(next(f))
 for i,start in [(0,4),(1,3),(1,2),(1,1),(2,0),(8,0)]:
  spec=seq[i];r=sum(spec[2])
  for flag in range(2):
   for mask in range(0,16 if flag else 1,1<<start):
    for end in range(2):
     n,r0=map(int,next(f).split());assert r==r0
     for _ in range(n):next(f)
     terms=signed(spec,start,2*flag,mask>>1|end<<3,mask)
     print(len(terms),r,file=out)
     for a in terms:print(*a,file=out)
 out.write(f.read())
# Rebuild the partial-block rank stream with identical ordinary activation scaling.
src=Path('offblock_rank.py').read_text()
src=src.replace("exec(p.split('def run():')[0])", "p=p.replace('+a*2**(j+1)','+a')\nexec(p.split('def run():')[0])")
import contextlib
with (path/'rank.dat').open('w')as data,contextlib.redirect_stdout(data):exec(src)
