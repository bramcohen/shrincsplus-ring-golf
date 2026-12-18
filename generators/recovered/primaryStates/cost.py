import re,pathlib
for h in [10,11]:
 p=pathlib.Path(f'Uniform2754ChainLateProofH{h}Data.lean')
 nodes=[(int(a),int(b),int(c,16),int(v,16)) for a,b,c,v in re.findall(r'⟨(-?\d+),(\d+),0x([0-9a-f]+),0x([0-9a-f]+)⟩',p.read_text())]
 if h==10:
  words=[int(v,16) for v in re.findall(r'=> 0x([0-9a-f]+)',p.read_text())]
  nodes=[((w%4096)-1,(w>>12)%4096,(w>>24)%2**144,(w>>168)%2**3472) for j in range(3051) for w in [words[j//32]>>(3640*(j%32))]]
 assert len(nodes)==(3051 if h==10 else 6121)
 seen={}
 for j,(l,r,k,v) in enumerate(nodes):
  w=int(r==1<<h)
  for i in range(h):
   d=1<<(h-i-1)
   x=(r+d)//(2*d)
   if l<max(0,(2*x-1)*d)<=r<min(1<<h,(2*x+1)*d):
    q=seen[r,min(1<<h,(2*x+1)*d)]
    assert (k>>(13*i))%8192==q,(j,l,r,q)
    w+=(nodes[q][3]%(1<<(112*30)))<<112
  assert w==v,j
  assert (l,r) not in seen
  seen[l,r]=j
 print(h,len(nodes),p.stat().st_size)
 order={}
 def calc(l,r):
  if (l,r) in order:return
  for i in range(h):
   d=1<<(h-i-1)
   x=(r+d)//(2*d)
   if l<max(0,(2*x-1)*d)<=r<min(1<<h,(2*x+1)*d):calc(r,min(1<<h,(2*x+1)*d))
  order[l,r]=len(order)
 calc(-1,0)
 print(len(order),order==seen,next(((a,b) for a,b in zip(seen,order) if a!=b),None))
