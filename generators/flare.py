"""Compare full-width endings with the same digit and rank budget."""
from fullswap import *
from collections import Counter
from math import log2
import json
W=2049
A=((8,13),(7,12),(8,13))
aac=A*2+((8,13),(7,12),(8,14))
for c in range(5,10):
 for t in range(8,18):
  caps[c,t]=[c]*4;total[c,t]=t

def endcost(k,a,b,c):
 return (a+b+c+3,a+1+2*(b+c)+2,2*a+4*(b+c)+4)[k]
def choices(a,b,c,t):
 return [(x,y,t-x-y)for x in range(a+1) for y in range(max(0,t-x-c),min(b,t-x)+1)]
def labels(a,b,c,t):
 w=choices(a,b,c,t)
 return [w[((i+1)*len(w)-1)//255] for i in range(255)]
def single(a,b,c,t):
 # Per-helper count of successful target ranks among 4*255. A sister
 # can supply guard zero only with a fully disclosed second chain.
 w=choices(a,b,c,t); n=len(w)
 lead=max(0,t-b)
 out=0
 for j,(x,y,z) in enumerate(w):
  count=(j+1)*255//n-j*255//n
  more=(min(x,t)-lead+1) if y==b and x>=lead and t<=a+b else 0
  # ranks with last digit zero are last in each x row
  if more:
   more=sum((i+1)*255//n-i*255//n for i,(p,q,r) in enumerate(w) if p<=x and r==0)
  out+=count*(count+more)**2
 return out
def guards():
 frontier=[{} for _ in range(3)]
 for a in range(3,19):
  for b in range(3,19):
   for c in range(3,21):
    for t in range(max(5,(a+b+c)//2-3),min(24,(a+b+c)//2+4)):
     v=a+b+t+4 # preserve original 44-call accounting
     if v>60:continue
     z=single(a,b,c,t)
     for k in range(3):
      cost=endcost(k,a,b,c)
      key=cost,v
      val=z,(a,b,c,t)
      if val<frontier[k].get(key,(10**12,())):frontier[k][key]=val
 return frontier
def mid(seq):
 if seq=='M':return old,2240,[255]*12,'M'*12
 s=list('AB')+list(seq)
 return tuple(cost(u,s)for u in U),1832+sum(4*(k[0]+1)+k[1] for k in seq),R*3,seq
def variants():
 yield 'M','M'
 yield 'AAC',aac
 for c in range(5,10):
  for d in range(5,10):
   for t in range(2*c-4,2*c):
    for u in range(2*d-4,2*d):
     if min(t,u)<8 or max(t,u)>17:continue
     yield f'{c}/{t}-{d}/{u}',((c,t),(d,u),(c,t))*3

def main():
 F0=guards()
 # AAC has 6 words of cap 8 and 3 of cap 7.
 common=price(mid(aac)[0])+W*(36+6*4*8+3*4*7)-1537*9+512*146
 out=[]
 for name,seq in variants():
  fs,v,rs,seq=mid(seq)
  cap=caps[seq[-1]][-1]
  budget=(72094+512*146-1537*7 if name=='M' else common-W*sum(4*(k[0]+1)for k in seq))
  if budget<12*W:continue
  for k,tab in enumerate(F0):
   good=[(z,h,w,g) for (h,w),(z,g) in tab.items() if h*W<=budget and v-44+w<=2259]
   if not good:continue
   z,h,w,g=min(good)
   x=[-log2(prod(fast(key,r)[m][0]/r**(m+2)for key,r in zip(seq,rs))) for m in range(4)]
   out.append(dict(name=name,k=k,guard=g,verify=v-44+w,slack=budget-h*W,single=z,mid=x,score=2*x[0]-log2(z/(255*1020**2))))
 for k in range(3):
  rows=sorted((r for r in out if r['k']==k),key=lambda r:-r['score'])
  for row in rows[:2]+[r for r in rows if r['name'] in ('AAC','M')]:
   name=row['name']
   seq=dict(variants())[name]
   fs,v,rs,seq=mid(seq)
   h=endcost(k,*row['guard'][:3])
   b=tuple(x+1537*(caps[seq[-1]][-1]+1)-512*146+W*h for x in fs)
   assert price(b)==row['slack']
   print(k,name,row['guard'],row['verify'],row['slack'],row['single'],*(round(x,3)for x in [row['score'],*row['mid']]))
 Path('flare.json').write_text(json.dumps(out,indent=1)+'\n')
if __name__=='__main__':main()
