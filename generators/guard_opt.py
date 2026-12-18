import numpy as np,json
from flare_moment import *
def scores(g,w):
 a,b,c,t=g
 words=choices(*g);x,y,z=np.array(words).T
 w=np.array(w);assert sum(w)==255
 f=np.zeros((a+1,b+1,c+1),dtype=int)
 f[x,y,z]=w
 for i in range(3):f=f.cumsum(axis=i)
 def mx(x):return np.maximum(x[:,None],x)
 X,Y,Z=map(mx,(x,y,z))
 single=w+(y==b)*f[x,b,0]
 same=f[X,Y,Z]+(Y==b)*f[X,b,0]
 sib=f[X,b,z]+f[X,b,z[:,None]]
 part=f[a,y,z]+(y==b)*f[a,b,0]
 opp=part+part[:,None]
 h=w[:,None]*w
 return [int(w@(single**2)),int((h*(same**2+sib**2+2*opp**2)).sum()),int((h*(same+sib+2*opp)).sum())]
def wt(g,p=0):
 n=len(choices(*g))
 return np.diff((255*np.arange(n+1)+p)//n).tolist()
old=(9,12,19,19)
ref=scores(old,model['weight'])
def run():
 print(ref)
 v=[]
 for a in range(4,18):
  for b in range(4,19):
   for t in range(40-a-b, max(10,40-a-b-4),-1):
    for c in range(t,max(6,t-8),-1):
     g=(a,b,c,t)
     if len(choices(*g))<85:continue
     w=wt(g);r=scores(g,w)
     v.append((r,g,w))
 for r,g,w in sorted(v,key=lambda x:x[0][1])[:10]:
  print(g,len(w),[log2(a/b)for a,b in zip(ref,r)])
 json.dump(sorted(v,key=lambda x:x[0][1])[:100],open('guard_opt.json','w'))
if __name__=='__main__':run()
