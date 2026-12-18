from pathlib import Path
from functools import cache
import re,collections
@cache
def read(m):
 p=Path('Uniform2754Chain'+m+'.lean')
 return p.read_text() if p.exists() else ''
def graph(m,skip=()):
 todo=collections.deque([(m,[])])
 seen={}
 while todo:
  k,path=todo.popleft()
  if k in seen or k in skip:continue
  seen[k]=path+[k]
  todo.extend((s,seen[k]) for s in re.findall(r'^import Uniform2754Chain(\w+)',read(k),re.M))
 return seen
if __name__=='__main__':
 for skip in [(),('PrefixProofIndexEnd6','PrefixProofDeckB5N6','PrefixProofDeckB4N6')]:
  g=graph('FootprintFourthPaid',skip)
  print(len(g),sum(len(read(x).encode()) for x in g))
  for p in ['PrefixProofDeckB5N6','PrefixProofDeckB4N6','PrefixProofIndexEnd6','OrderedProofNativeCombinedQ6','PrefixProofDeckB5N6E0X0']:
   if p in g:print(' '.join(g[p]))
  print(sorted(g,key=lambda x:-len(read(x)))[:6])
