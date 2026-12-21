"""Aggregate the generated billing proofs in small blocks."""
from pathlib import Path
from hashlib import sha256
from collections import defaultdict
import sys

HERE = Path(__file__).resolve().parent
PREFIX = 'Uniform2754LateWeighted'
HEAD = """namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Billing
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
"""
END = """end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
"""


def gather():
    for line in (HERE/'charges.txt').read_text().splitlines():
        j,k,n,_,_,*cells=line.split()
        key=f'R{j}K{k}N{n}'
        for pair in cells:
            size,t=map(int,pair.split(','))
            if size:
                yield 'High',key,f'⟨{k},{n},{j},{size},{t}⟩',f'Fast.{key}.paid{size}'
            else:
                yield 'LateCell',key,f'⟨{j},{k},{int(n)-1},{t}⟩',f'Fast.{key}.paid'


def block(kind,tag,rows):
    deps=sorted({key for key,e,p in rows})
    name=f'{kind}Block{tag}'
    src='import '+PREFIX+'Receipts\n'
    for key in deps:
        src+=f'import {PREFIX}Bill{key}\n'
    src+='\n'+HEAD
    src+=f'\ndef cells{name} : List {kind} := [\n  '
    src+=',\n  '.join(e for key,e,p in rows)+']\n'
    src+=f'\ntheorem checked{name} : Checked {kind}.valid cells{name} :=\n'
    for key,e,p in rows:
        src+=f'  Checked.cons (P := {kind}.valid) (e := {e}) {p} (\n'
    src+='  Checked.nil'+')'*len(rows)+'\n\n'+END
    return name,src


def join(kind,blocks):
    def tree(names,op):
        if len(names)==1:
            return names[0]
        i=len(names)//2
        return op(tree(names[:i],op),tree(names[i:],op))
    src=''.join(f'import {PREFIX}{name}\n' for name in blocks)+'\n'+HEAD
    src+=f'\ndef cells{kind} : List {kind} :=\n  '
    src+=tree(['cells'+n for n in blocks],lambda l,r:f'({l} ++ {r})')
    src+=f'\n\ntheorem checked{kind} : Checked {kind}.valid cells{kind} :=\n  '
    src+=tree(['checked'+n for n in blocks],lambda l,r:f'(Checked.append {l} {r})')
    return kind+'All',src+f'\n\n#print axioms checked{kind}\n'+END


def modules():
    entries=list(gather())
    for kind,count in [('High',3261),('LateCell',447)]:
        rows=[(k,e,p) for a,k,e,p in entries if a==kind]
        assert len(rows)==len(set(rows))==count
        names=[]
        for i in range(0,count,60):
            name,src=block(kind,i//60,rows[i:i+60])
            names.append(name)
            yield name,src
        yield join(kind,names)

def late_table():
    data=defaultdict(lambda: [0]*28)
    for line in (HERE/'charges.txt').read_text().splitlines():
        j,k,n,_,_,*cells=line.split()
        if int(n)>28:
            continue
        t=int(cells[0].split(',')[1])
        data[int(j),int(k)][int(n)-1]=t
    assert sum(map(sum,data.values()))==70736326
    src='import '+PREFIX+'Receipts\n\n'+HEAD
    src+="""
def lateRow (j k : ℕ) : List ℕ :=
  match j,k with
"""
    for (j,k),ts in sorted(data.items()):
        src+=f'  | {j},{k} => ['+','.join(map(str,ts))+']\n'
    return src+"""  | _,_ => []

def ticks (j : Fin 44) (k : Fin 3) (i : Fin 28) : ℕ := (lateRow j.val k.val).getD i.val 0

def selected (j : Fin 44) (i : Fin 28) : Prop :=
  32 ≤ j.val ∧ j.val < 40 ∧ (if j.val ≤ 34 then 10 else if j.val = 35 then 9 else 11) ≤ i.val + 1

instance (j : Fin 44) (i : Fin 28) : Decidable (selected j i) := by unfold selected; infer_instance

"""+END


def cover():
    return f"""import {PREFIX}LateTable
import {PREFIX}LateCellAll
import {PREFIX}Contracts

"""+HEAD+"""
theorem complete : ∀ (j : Fin 44) (k : Fin 3) (i : Fin 28), selected j i →
    (⟨j,k,i,ticks j k i⟩ : LateCell) ∈ cellsLateCell := by decide +kernel

theorem late_paid (j : Fin 44) (k : Fin 3) (i : Fin 28) (s : selected j i) :
    late j k i (ticks j k i) :=
  checkedLateCell.late_cell (j:=j) (k:=k) (i:=i) (ticks:=ticks j k i) (complete j k i s)

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical in
theorem proj_fits (B : Late.Rows.Budget)
    (alloc : ∀ j k i, Late.Rows.Row j i → Late.needsProjection j i → ticks j k i ≤ B.proj j k i) :
    Late.Rows.ProjFits B :=
  projected_fits ticks (fun j k i hr np => late_paid j k i ⟨hr.1,np⟩) B alloc

#print axioms late_paid
#print axioms proj_fits
"""+END


def outputs():
    for name,source in list(modules())+[('LateTable',late_table()),('LateCoverage',cover())]:
        yield PREFIX+name+'.lean', source.encode()


if __name__ == '__main__':
    src=Path(sys.argv[1])
    checks={name:digest for digest,name in
            (s.split() for s in (HERE/'COLLECT.sha256').read_text().splitlines())}
    result=dict(outputs())
    if len(result)!=67 or checks!={f:sha256(s).hexdigest() for f,s in result.items()}:
        raise ValueError('Collection checksums differ')
    for name,source in result.items():
        p=src/name
        if p.exists() and p.read_bytes()!=source:
            raise FileExistsError(f'Different file at {p}')
    src.mkdir(parents=True,exist_ok=True)
    for name,source in result.items():
        p=src/name
        if not p.exists():
            p.write_bytes(source)
    print(f'Verified {len(result)} collection modules in {src}')
