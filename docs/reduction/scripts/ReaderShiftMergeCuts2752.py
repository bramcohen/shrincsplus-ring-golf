"""Count live weighted prefixes and restart at every offer cut."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path('docs/reduction/scripts').resolve()))
import ReaderOffer2752 as PO
from collections import Counter
C=PO.C
stats=Counter()
edges=C.edge_bank(C.page('EBankDefs'))
for q,u in [(q,16) for q in range(9,28)]+[(q,32) for q in range(12,26)]:
 rad,quota,_=C.cell_inputs(q,u,C.page(f'Cell{q}_{u}Defs'))
 read=PO.make(q,u,quota,Counter())
 for j in range(11 if u==16 else 5):
  shape = (0 if j == 0 else 1 if u == 16 else 2) if j < 2 else 4 if j <= 7 else 5
  seen=set()
  prev=[]
  rows=0
  for k in range(9):
   for d in range(10-k):
    for h in range(10-k-d):
     for w in range(10-k-d-h):
      if j==0 and (not k or d+h+w) or j==1 and h+w or j==2 and w:continue
      if j>=4 and w not in (0,9-k-d-h):continue
      if k+d==0 or (j==1 and k+d>8):continue
      pay,terms=read(rad,j,k,d,h,w)
      merged=Counter()
      for *key,v in terms:merged[tuple(key)]+=v
      row=[]
      for a,v in merged.items():
       group=edges.get((shape,a[1],k,a[0]))
       if group and any(t!=f for _,_,t,f,_ in group):
        row.append((k,d,*a,v))
      length=0
      for a,b in zip(row,prev):
       stats['comparisons']+=1
       if a!=b:break
       length+=1
      if j==3:
       stats["original3"]+=len(row)
       for a in row[length:] if rows%32 else row:
        stats["count3"]+=1
        stats["limbs3"]+=(a[-1].bit_length()+63)//64
        stats["peak3"]=max(stats["peak3"],a[-1].bit_length())
      prev=row
      stats['adjacent']+=length
      stats['clipped']+=length if rows%32 else 0
      stats['positive']+=int(length>0 and rows%32!=0)
      stats['all']+=len(row)
      rows+=1
      for i in range(1,len(row)+1):seen.add(tuple(row[:i]))
  stats['distinct']+=len(seen)
  stats['rows']+=rows
assert stats['distinct']+stats['adjacent']==stats['all']
print(stats)
print(stats['original3'],stats['count3'])
