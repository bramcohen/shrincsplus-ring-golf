#!/usr/bin/env python3
# closure.py: import closure of SignLogCompleteAssembly2752 from src/*.lean (no Lean needed). Writes closure.txt (topological order) and imports.tsv
import re,sys,os,collections
S='src'
mods={f[:-5] for f in os.listdir(S) if f.endswith('.lean')}
imp={}
for m in mods:
    t=open(f'{S}/{m}.lean',errors='replace').read()
    imp[m]=[x for x in re.findall(r'^import\s+(\S+)',t,re.M) if x in mods]
root='SignLogCompleteAssembly2752'
seen=set(); order=[]
def dfs(m):
    st=[(m,iter(imp[m]))]; seen.add(m)
    while st:
        n,it=st[-1]
        for c in it:
            if c not in seen: seen.add(c); st.append((c,iter(imp[c]))); break
        else: order.append(n); st.pop()
dfs(root)
open('closure.txt','w').write('\n'.join(order)+'\n')
open('imports.tsv','w').write(''.join(f"{m}\t{' '.join(imp[m])}\n" for m in order))
ext=collections.Counter()
for m in order:
    for x in re.findall(r'^import\s+(\S+)',open(f'{S}/{m}.lean',errors='replace').read(),re.M):
        if x not in mods: ext[x.split('.')[0]]+=1
print(len(order),'modules in closure of',root,'; external import roots:',dict(ext.most_common(6)))
