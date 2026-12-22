"""Four shared profiles and the two matrix lookups for load 17."""
from pathlib import Path
import rates as a
Q=17
DD=8
prefix='Uniform2754PairedLow'
ns='Alias29.PairLite.Tape.P1.Compact'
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
def matrix(b):
 block=4+(b>=8)
 out=''
 for name in ('low','high','wide'):
  out+=f'def {name} : Table := fun k d i =>\n  match k,d,i with\n'
  for k in range(Q+1 if name=='wide' else 6):
   for d in range(8 if name=='high' else 0, DD if name=='low' else Q-k+1):
    n=k+d; U=8*(16*(2025 if b>=8 else 1445))**(n+1)
    for i in range(2):
     A=Z=0
     for e in range(d+1 if name=='low' else 1):
      den,tab=(a.kernel(block,k,e,d-e) if name=='low' else a.mixed(block,k,d) if name=='wide' else a.raised(4,k,d))
      for (sel,o,t),v in tab.items():
       if sel!=i:continue
       for j,w in enumerate(v):
        x,r=divmod(U*w,den);assert r==0
        A+=x; Z+=x<<((365+20*n)*(6*(n+1)*e+6*j+2*t+o))
     out+=f'  | {k},{d},{str(bool(i)).lower()} => ({A},0x{Z:x})\n'
  out+='  | _,_,_ => (0,0)\n'
 out+=f'''def data : Data := ⟨low,high,wide⟩
'''
 name=f'Profile{Q}B{b}'
 save(name,out,['Compact'])

for b in (7,9):matrix(b)
stem='Uniform2754PairedLow'
def save(out,imports,s):
 ns=f'Alias29.PairLite.Tape.P1.Compact.Profile28B{b}'
 lines=''.join(f'import {stem}{k}\n'for k in imports)
 lines+=f'''namespace {ns}
open FastRows
set_option maxRecDepth 66000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 750000
{s}
end {ns}
'''
 p=Path(stem+out+'.lean')
 if not p.exists() or p.read_text()!=lines:p.write_text(lines)
def atom(z):
 if len(z)<=6000:return '0x'+(z.lstrip('0') or '0')
 m=len(z)//2
 return f'(catHex {4*(len(z)-m)} {atom(z[:m])} {atom(z[m:])})'
def matrix(b):
 block=4+(b>=8)
 prof='Profile28B'+str(b)
 base='Profile17B'+str(b)
 out='def catHex (n a b : Nat) := (a <<< n) + b\n'
 for name in ('low','high','wide'):
  out+=f'def {name} : Table := fun k d i =>\n  match k,d,i with\n'
  for k in range(29 if name=='wide' else 6):
   for d in (range(8,9) if name=='low' else range(max(0,18-k),29-k)):
    n=k+d; U=8*(16*(2025 if b>=8 else 1445))**(n+1)
    for i in range(2):
     A=Z=0
     for e in range(d+1 if name=='low' else 1):
      den,tab=(a.kernel(block,k,e,d-e) if name=='low' else a.mixed(block,k,d) if name=='wide' else a.raised(4,k,d))
      for (sel,o,t),v in tab.items():
       if sel!=i:continue
       for j,w in enumerate(v):
        x,r=divmod(U*w,den);assert r==0
        A+=x; Z+=x<<((365+20*n)*(6*(n+1)*e+6*j+2*t+o))
     out+=f'  | {k},{d},{str(bool(i)).lower()} => ({A},{atom(format(Z,"x"))})\n'
  out+='  | _,_,_ => (0,0)\n'
 out+=f'''def data : Data := ⟨
  fun k d i => if d<8 then {base}.data.low k d i else low k d i,
  fun k d i => if k+d≤17 then {base}.data.high k d i else high k d i,
  fun k d i => if k+d≤17 then {base}.data.broad k d i else wide k d i⟩'''
 save(prof,[base],out)

for b in (7,9):matrix(b)

def lookup(name, field, intro, ending):
    text = Path(stem+'Profile17B9.lean').read_text()
    body = text.split('def '+field+' : Table')[1].split('match k,d,i with\n')[1].split('  | _,_,_')[0]
    Path(stem+name+'.lean').write_text(intro+body+ending)
lookup('Matrix', 'low', '''import Uniform2754PairedLowBatch
namespace Alias29.PairLite.Tape.P1
open FastRows
set_option maxRecDepth 65000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 650000
def slab9 (k d : Nat) (i : Bool) : Nat × Nat :=
  match k,d,i with
''', '''  | _,_,_ => (capital registered 16 9 k d false i,slab registered 16 9 k d false i)
def lit (B : Rates) (f k x y d e : Nat) :=
  let g := canon (k+d) (fun a => gain B false (if f=2 then 1 else f) a x y)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := (slab9 k d i).1
  if cap=0 then 0 else
  if cap * acc (flat g) m < 2^s then
    let p := (slab9 k d i).2 * forward s (flat g) m
    roundUp (field s p (m*e+(m-1))) (unit 9 (k+d))
  else slabPay registered 16 9 k d false i g e
def lits (B : Rates) := memo (fun _ f k x y z =>
  let n := 17-k-size x
  let L := fun d => canon (clipped n d y) (fun r => lit B f k x r d)
  let U := fun d => peak (sharing registered 16 9 B false true f k 0 0 d) d
  compose 16 9 8 n y z L U)
end Alias29.PairLite.Tape.P1
''')
lookup('Upper', 'high', '''import Uniform2754PairedLowMatrix
namespace Alias29.PairLite.Tape.P1
open FastRows
set_option maxRecDepth 65000
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 650000
def peak9 (k d : Nat) (i : Bool) : Nat × Nat :=
  match k,d,i with
''', '''  | _,_,_ => (0,0)
def ceiling9 (B : Rates) (f k d : Nat) :=
  let g := canon (k+d) (fun a => gain B true (if f=2 then 1 else f) a 0 0)
  let i := decide (f=2)
  let m := nr k d
  let s := stride k d
  let cap := (peak9 k d i).1
  if d<8 ∨ 6≤k ∨ 17<k+d then peak (sharing registered 16 9 B false true f k 0 0 d) d
  else if cap * acc (flat g) m < 2^s then
    let p := (peak9 k d i).2 * forward s (flat g) m
    roundUp (field s p (m-1)) (unit 9 (k+d))
  else peak (sharing registered 16 9 B false true f k 0 0 d) d
def price9 (B : Rates) := memo (fun _ f k x y z =>
  let n := 17-k-size x
  let L := fun d => canon (clipped n d y) (fun r => lit B f k x r d)
  compose 16 9 8 n y z L (ceiling9 B f k))
end Alias29.PairLite.Tape.P1
''')
