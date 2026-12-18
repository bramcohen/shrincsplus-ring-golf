from pack_high_integrated import *
from pathlib import Path
for u,s,s0 in zip(WID,SLOTS,[25,30,36]):
 pp=probs(W['G'][2],s)
 v=[list(map(float,x.split())) for x in Path('/tmp/paired_joint29/results'+str(u)).read_text().splitlines()]
 old=[];cur=[]
 for q in range(1,min(29,len(v)+1)):
   mult=float(pp[q]/OG[u,q]*s/s0)
   old.append([z*mult for z in ledger.d[u,q]])
   cur.append(v[q-1][2:5])
 print(u,len(v),np.sum(old,axis=0),np.sum(cur,axis=0),np.max(np.abs(np.array(cur)-np.array(old)),axis=0))
