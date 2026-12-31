"""Screen signer proof bodies for literal reuse, with the original declarations as controls."""
from collections import Counter,defaultdict
from pathlib import Path
import re,hashlib
import sys
p=Path(sys.argv[1])
groups=defaultdict(Counter)

blocks=Counter()
headers=Counter()
files={}
for row in open(p/'signer'):
 k,n,b,z=row.split()
 if n.startswith('SignLog') and k!='extra':files[n]=(p/'signtext'/(n+'.lean'),b)
for row in open(p/'new'):
 k,n,b,*_=row.split()
 if n.startswith('SignLog'):files[n]=(p/'src'/(n+'.lean'),b)
for n,(path,b) in files.items():
 data=path.read_bytes()
 assert hashlib.sha1(b'blob %d\0'%len(data)+data).hexdigest()==b
 f=re.match('SignLog([A-Z][a-z]*[0-9]?)',n)
 g=groups[f[1] if f else 'other']
 g['files']+=1
 g['raw']+=len(data)
 t=data.decode()
 t=re.sub(r'/-.*?-/|--[^\n]*','',t,flags=re.S)
 lines=t.splitlines()
 header='\n'.join(s for s in lines if re.match(r'^(?:open |set_option |variable |namespace |end |import )',s))
 g['context']+=len(header.encode())
 for s in header.splitlines():
  headers[s]+=1
 stripped='\n'.join(s for s in lines if not re.match(r'^(?:open |set_option |variable |namespace |end |import )',s))
 g['body']+=len(stripped.encode())
 for m in re.finditer(r'^(?:(?:private|protected) )?(?:theorem|lemma) [^\n]+.*?(?=^\S|\Z)',stripped,re.M|re.S):
  x=m[0].split(':= by',1)
  if len(x)==2:
   code=' '.join(x[1].split())
   blocks[code]+=1
   g['proof']+=len(code.encode())
print(len(files))
print(sum(groups.values(),Counter()))
for k,g in sorted(groups.items(),key=lambda r:-r[1]['raw'])[:8]:print(k,g)
for c in [headers,blocks]:
 print(len(c),sum((v-1)*len(k.encode()) for k,v in c.items()),sum((v-1)*max(0,len(k.encode())-16) for k,v in c.items()))
 for k,v in sorted(c.items(),key=lambda r:-len(r[0])*(r[1]-1))[:3]:print(k[:88],v)

original=p/'signtext/OwnerMenu2752.lean'
assert hashlib.sha1(b'blob 7800\0'+original.read_bytes()).hexdigest()=='28b96a2929c98b62f8a075185c8ebb54879c9e09'
def body(path):
    t=path.read_text()
    start=t.index(':= by\n  have lo := e.frame_lo')
    last='exact (keep z sep (by omega) old).trans (b.mem z out (by omega))'
    return t[start:t.index(last,start)+len(last)].encode()
for stem in ('SignLogA5TipResult2752','SignLogCapMenuComplete2752','SignLogCapWalkTip2752'):
    assert body(files[stem][0])==body(original)
assert len(body(original))==3213
