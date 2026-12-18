import sys
sys.argv=['','Uniform2753OpenData.zip','/tmp/primaryStates/latest']
exec(open('uniform2753_open_diagnostic.py').read().split('for j in (32,33):')[0])
base=Path('/tmp/primaryStates/maxima')
for j in [32,33]:
 V=[0.]*29
 costs=[0.]*7
 count=0
 for u in [16,32,64]:
  for q in range(7,29):
   fn=base/f'unpruned_{u}_{q}'
   if not fn.exists():continue
   old=records(u,q)
   assert old==fn.read_text().splitlines(),(u,q)
   count+=1
   z=float(weight(u,q))*2*min(1,2*q/2048)
   cell=[0.]*29
   for s in (base/f'prof_{u}_{q}').read_text().splitlines():
    _,jj,h,x,y,mass=s.split()
    if int(jj)!=j:continue
    h,x,y=map(int,[h,x,y])
    p=[1.]+[0.]*q
    for i in range(q):
     r=(8 if i<x else 4 if i<x+y else 2 if i<h else 1)*g(u,j+1)*134/2048
     for t in range(i+1,0,-1):p[t]+=p[t-1]*r*t
    m=z*float.fromhex(mass)
    for t,r in enumerate(p):cell[t]+=m*r
    for i,w in enumerate([29,16,10,8,6,4,2]):
     costs[i]+=m*sum(max(p[l:l+w]) for l in range(0,q+1,w))
   vals=next(line.split()[3:] for line in old if int(line.split()[2])==j+1)
   for d,x in enumerate(vals):
    y=z*float(F(x))*(134*g(u,j+1))**d
    assert math.isclose(y,cell[d],rel_tol=1e-9)
    V[d]+=y
 if count:print(j,count,max(V),'one pass ratio',costs[0]/max(V),'one pass peak',costs[0])
