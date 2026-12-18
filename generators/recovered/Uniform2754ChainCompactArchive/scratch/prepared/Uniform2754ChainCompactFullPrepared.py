"""Generate sparse packed cell caches with kernel-checked equality to the archive."""
from pathlib import Path
import re,sys
prefix='Uniform2754ChainCompactFullPrepared'
ns='Uniform2754.ChainCompact.Full.Prepared'
def make(j,pilot):
    rows=Path(f'Uniform2754ChainCompactRows{j}.lean').read_text()
    cases=re.findall(r'^  \| (\d+),(\d+),(\d+) => End.expand',rows,re.M)
    if pilot:cases=[(k,r,m) for k,r,m in cases if k=='2' and r!='0']
    mod='Pilot' if pilot else str(j)
    s=f'''import {prefix}
import Uniform2754ChainCompactRows
namespace {ns}.S{mod}
set_option maxHeartbeats 12000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 210000
'''
    bindings=''
    for k,r,m in cases:
        v='r'+k+r+m
        body=f'make Page.Rows.blob {j} {k} {r} {m}'
        s+=f'def {v} : List Item := (eval% {body})\ntheorem {v}Eq : {v} = {body} := beq_iff_eq.mp (by decide +kernel)\n'
        bindings+=f'  | {k},{r},{m} => ⟨{v},{v}Eq⟩\n'
    s+=f'''def row (k r m : ℕ) : {{w : List Item // w = make Page.Rows.blob {j} k r m}} :=
  match k,r,m with
{bindings}  | _,_,_ => ⟨_,rfl⟩
'''
    if pilot:
        s+="""def book (j k r m : ℕ) : {w : List Item // w = make Page.Rows.blob j k r m} :=
  match j with
  | 4 => row k r m
  | _ => ⟨_,rfl⟩
def db : Directory := fun j k r m => (book j k r m).val
theorem good : Good Page.Rows.blob db := fun j k r m => (book j k r m).property
#print axioms good
"""
    Path(f'{prefix}{mod}.lean').write_text(s+f'end {ns}.S{mod}\n')
if sys.argv[1:] == ['pilot']:
    make(4,True)
    src=Path('Uniform2754ChainCompactFullVectorProbe.lean').read_text()
    s=src.replace('import Uniform2754ChainCompactFullVector','import Uniform2754ChainCompactFullPreparedPilot').replace('Full.Vector.Probe','Full.Prepared.Probe').replace('  amount Page.Rows.blob','  amount SPilot.db Page.Rows.blob')
    Path(f'{prefix}Probe.lean').write_text(s)
else:
    for j in range(6):make(j,False)
    s=''.join(f'import {prefix}{j}\n' for j in range(6))
    s+=f'''namespace {ns}
def book (j k r m : ℕ) : {{w : List Item // w = make Page.Rows.blob j k r m}} :=
  match j with
'''
    s+=''.join(f'  | {j} => S{j}.row k r m\n' for j in range(6))
    s+='''  | _ => ⟨_,rfl⟩
def db : Directory := fun j k r m => (book j k r m).val
theorem good : Good Page.Rows.blob db := fun j k r m => (book j k r m).property
#print axioms good
'''
    Path(f'{prefix}All.lean').write_text(s+f'end {ns}\n')
