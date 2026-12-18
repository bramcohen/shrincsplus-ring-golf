from pathlib import Path
import re
from functools import cache
@cache
def cost(m):
 f=Path(m+'.lean')
 return f.read_bytes() if f.exists() else b''
def graph(start):
 names=set()
 todo=[start]
 while todo:
  x=todo.pop()
  if x in names:continue
  names.add(x)
  todo.extend(re.findall('^import (Uniform(?:2753|2754Chain)\\w+)',cost(x).decode(),re.M))
 return names
def measure(s):return len(s),sum(len(cost(m)) for m in s)
a,b,c=map(graph,['Uniform2754ChainPrefixProofLeanOnly6U16QuickTotal','Uniform2754ChainFootprintFourthPaid','Uniform2753SlimResult'])
for group in [a,b,c,a-c,c-a]:print(measure(group))
d=graph("Uniform2753ThroughSix")
# Recompute reachability excluding original row.
def shared(start):
 todo=[start]; seen=set()
 while todo:
  m=todo.pop()
  if m.endswith('LeanOnly6U16QuickTotal') or m in seen:continue
  seen.add(m)
  todo+=re.findall('^import (Uniform(?:2753|2754Chain)\\w+)',cost(m).decode(),re.M)
 return seen
print('including neighbors',measure(d),measure(shared("Uniform2753ThroughSix")|c))
