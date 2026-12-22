"""Exact sparse restart states for six and the selected first step for seventeen."""
from pathlib import Path
import rates as a
q=6
stages=a.replay_direct(16,q,stop=5)
for m,prev in [(3,0),(6,3)]:
    W=stages[11-m][0]
    V={}
    for (k,x,y,z),arr in W.items():
        for f,v in enumerate(arr):
            assert 0<=v<2**208-1
            V[x,y,z]=V.get((x,y,z),0)+((v+1)<<(208*(3*k+f)))
    pref=f'Uniform2754PairedLowQ{q}M{m}'
    s=f"""import Uniform2754PairedLowCache
namespace Alias29.PairLite.Tape.P1.Q{q}M{m}
set_option maxRecDepth 66000
def cols : Columns := fun x y z =>
  match x,y,z with
"""
    for (x,y,z),w in sorted(V.items()):s+=f'  | {x},{y},{z} => 0x{w:x}\n'
    s+=f'''  | _,_,_ => 0
def base := sparseRoll registered 16 {q} {8+int(q>=26)} {m}
def edge := lookup cols base
end Alias29.PairLite.Tape.P1.Q{q}M{m}
'''
    if prev:
        s=f'import Uniform2754PairedLowQ{q}M{prev}\n'+s.replace(f'def base := sparseRoll registered 16 {q} {8+int(q>=26)} {m}',f'def base := restart 16 {q} {8+int(q>=26)} {prev} Q{q}M{prev}.edge {m-prev}')
    Path(pref+'.lean').write_text(s)
W,H=a.replay_direct(16,17,stop=10)[10]
mask=int((a.P/'step.txt').read_text(),16)
V={}
for (k,x,y,z),arr in W.items():
    if not (mask >> (((k*9+x)*9+y)*9+z)) & 1:continue
    for f,v in enumerate(arr):
        V[x,y,z]=V.get((x,y,z),0)+((v+1)<<(208*(3*k+f)))
wide=sum(v<<(208*(3*k+f)) for k,row in enumerate(H) for f,v in enumerate(row))
s='''import Uniform2754PairedLowSelect
namespace Alias29.PairLite.Tape.P1.M17S1
set_option maxHeartbeats 200000000
set_option maxRecDepth 66000
set_option exponentiation.threshold 750000
def payload : Columns := fun x y z =>
  match x,y,z with
'''
for (x,y,z),v in sorted(V.items()):s+=f'  | {x},{y},{z} => 0x{v:x}\n'
s+=f'''  | _,_,_ => 0
def prior := memo (fastFinish 17)
def stage := joinedStep 16 10 17 8 prior
def wideBits : Nat := 0x{wide:x}
def nextTable := layer 17 stage payload wideBits
end Alias29.PairLite.Tape.P1.M17S1
'''
Path('Uniform2754PairedLowM17S1.lean').write_text(s)
