from pathlib import Path
import sys
import rates as a

prefix='Uniform2754PairedLow'
ns='Alias29.PairLite.Tape.P1.Compact'
masks={}
for line in (a.P/'masks.txt').read_text().splitlines():
    q,b,raw=line.split()
    m=int(raw,16)
    masks.setdefault(int(q),{})[int(b)]={(i//729,i//81%9,i//9%9,i%9) for i in range(4374) if m>>i & 1}
def save(name,body,imports,space=None):
 s=''.join(f'import {prefix}{m}\n' for m in imports)
 namespace=ns+'.'+(space or name)
 s+=f'''namespace {namespace}
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 750000
{body}end {namespace}
'''
 p=Path(prefix+name+'.lean')
 if not p.exists() or p.read_text()!=s:p.write_text(s)
def render(q):
 Q=17 if q<=17 else 28
 D=8+(q>=26)
 stages=a.replay_direct(16,q,mask=masks[q])
 for b in range(10,1,-1):
  W,H=stages[b]; V={}
  for (k,x,y,z),arr in W.items():
   for f,v in enumerate(arr):
    assert 0<=v<2**208-1
    V[x,y,z]=V.get((x,y,z),0)+((v+1)<<(208*(3*k+f)))
  assert all(0<=v<2**208 for r in H for v in r)
  w=sum(v<<(208*(3*k+f)) for k,r in enumerate(H) for f,v in enumerate(r))
  name=f'Run{q}B{b}'
  profile=f'Profile{Q}B{9 if b>=8 else 7}'
  prev=f'Run{q}B{b+1}'
  imports=[profile,'DigitTest']+(['Trim'] if q!=17 else [])+([prev] if b<10 else [])
  source=f'{prev}.result' if b<10 else f'memo (fastFinish {q})'
  s='def offers : Columns := fun x y z =>\n  match x,y,z with\n'
  for (x,y,z),v in sorted(V.items()):s+=f'  | {x},{y},{z} => 0x{v:x}\n'
  s+=f'''  | _,_,_ => 0
def enormous := 0x{w:x}
def source := {source}
def raw := stage {profile}.data {q} {D} {b} source
def result := layer {q} raw offers enormous
'''
  if q!=17:s=s.replace('def raw := stage','def raw := trimStage')
  checks=f'''theorem digits : coherentCheck offers = true := by decide +kernel
theorem broadOK : wideTest {q} raw enormous = true := by decide +kernel
'''
  if q==17:
   save(name,s,imports)
  else:save(name,s+checks,imports)

for q in map(int,sys.argv[2:]):
 render(q)
 print(q,flush=True)
