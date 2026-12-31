import re, math, subprocess, hashlib
def read(n,w):
 out=[]
 for _ in range(n):
  b=53 if w%512<256 else 98
  x=(w>>9)%2**b
  out.append(x<<(w%256))
  w>>=9+b
 assert not w
 return out
r={}
ref='30de3cd1af9076eb5abd4fcf224280e10971261c'
for p in ('Book','SparseBook','Archive'):
 text=subprocess.check_output(['git','show',ref+':src/Uniform2754HighSourceEncoded'+p+'.lean']).decode()
 for name,s in re.findall(r'def (\w+) : Ledger := eval% ShrinkRolling2752.ledger \[(.*?)\]',text,re.S):
  r[name]=[read(int(n),int(w,16)) for n,w in re.findall(r'\((\d+),0x([0-9a-f]+)\)',s)]
def curve(a,n):
 return [sum(math.comb(h,j)*v for j,v in enumerate(a)) for h in range(n)]
def ceil(x,d):return (x+d-1)//d
def check(lower,upper):
 assert len(lower)==len(upper)==79
 assert all(len(a)==len(b)==79-k for k,(a,b) in enumerate(zip(lower,upper)))
 assert all(x<=y for a,b in zip(lower,upper) for x,y in zip(a,b))
 print(sum(x!=y for a,b in zip(lower,upper) for x,y in zip(a,b)))
out={}
for t,key in [('tuned','receipt'),('sparseTuned','sparseReceipt')]:
 out[key]=[curve(a,79-k) for k,a in enumerate(r[t])]
 check(r[key],out[key])
def get(a,j):return a[j] if j<len(a) else 0
out['archive']=[[ceil(max(get(a,j),get(b,j))*256**j,math.factorial(j)) for j in range(79-k)] for k,(a,b) in enumerate(zip(r['tuned'],r['sparseTuned']))]
check(out['archive'],r['archive'])
for k in range(6):
 row=r['sparseTuned'][k]
 p=(7*(35-k)+5)//10
 vals=curve(row+[0]*(p-len(row))+[ceil(2**128,math.comb(35-k,p))],79-k)
 assert all((x if k+h<35 else 2**128)<=vals[h] for h,x in enumerate(out['sparseReceipt'][k]))
print(hashlib.sha256(repr(out).encode()).hexdigest())
