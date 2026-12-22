"""Generate bottom-up geometry certificates. Lean checks the arcs and every sum."""
from pathlib import Path

def edges(h,l,r):
    for i in range(h):
        d=1<<(h-i-1)
        x=(r+d)//(2*d)
        a=max(0,(2*x-1)*d)
        b=min(1<<h,(2*x+1)*d)
        if l<a<=r<b:
            yield i,b

def generate(h):
    nodes={}
    def visit(l,r):
        key=l,r
        if key not in nodes:
            link=0
            price=int(r==1<<h)
            for i,b in edges(h,l,r):
                idx,v=visit(r,b)
                link+=idx<<(13*i)
                price+=v<<112
            nodes[key]=len(nodes),price%(1<<(112*31))
            entries.append(f'⟨{l},{r},{hex(link)},{hex(nodes[key][1])}⟩')
        return nodes[key]
    entries=[]
    j,v=visit(-1,0)
    assert j+1==len(nodes)<=8192
    ns='Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.H'+str(h)
    lines=['import Uniform2754ChainLateProofGraph','namespace '+ns,
        'set_option maxHeartbeats 14000000','set_option maxRecDepth 24000',
        'set_option Elab.async false','def data : ℕ → List Node']
    for i in range(0,len(entries),16):
        lines.append(f'  | {i//16} => ['+',\n    '.join(entries[i:i+16])+']')
    lines+=['  | _ => []','def table (j : ℕ) := (data (j/16))[j%16]?.getD (⟨0,0,0,0⟩ : Node)']
    if h==10:
        lines=lines[:4]+['set_option Elab.async false','def words : ℕ → ℕ']
        blocks=[0]*((j+32)//32)
        for (l,r),(idx,price) in nodes.items():
            link=sum(nodes[r,b][0]<<(13*i) for i,b in edges(h,l,r))
            value=l+1+(r<<12)+(link<<24)+(price<<168)
            assert value.bit_length()<=3640 and 0<=l+1<4096 and r<4096
            blocks[idx//32]+=value<<((idx%32)*3640)
        for i,word in enumerate(blocks):
            lines.append(f'  | {i} => {hex(word)}')
        lines+=['  | _ => 0','def table (j : ℕ) : Node :=',
            '  let w := words (j / 32) >>> ((j % 32)*3640)',
            '  ⟨((w % 4096 : ℕ) : ℤ) - 1, ((w >>> 12) % 4096 : ℕ), (w >>> 24) % 2^144, (w >>> 168) % 2^3472⟩']
    if h<10:
        lines.append(f'theorem checked : ∀ i : Fin {j+1}, check {h} table i.val = true := by decide +kernel')
    else:
        stem=f'Uniform2754ChainLateProofH{h}'
        Path(stem+'Data.lean').write_text('\n'.join(lines+['end '+ns])+'\n')
        modules=[]
        proofs=[]
        for start in list(range(0,min(4608,j+1),768))+list(range(4608,j+1,384)):
            n=min(768 if start<4608 else 384,j+1-start)
            mod=stem+'Rows'+str(start)
            modules.append('import '+mod)
            Path(mod+'.lean').write_text(f"""import {stem}Data
namespace {ns}
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
theorem row{start} : ∀ i : Fin {n}, check {h} table ({start} + i.val) = true := by decide +kernel
#print axioms row{start}
end {ns}
""")
            proofs.extend([f'  by_cases e{start} : i.val < {start+n}',
                f'  · have a := row{start} ⟨i.val-{start},by omega⟩',
                f'    simpa only [Nat.add_sub_of_le (show {start} ≤ i.val by omega)] using a'])
        lines=modules+['namespace '+ns,'set_option maxRecDepth 24000',
            f'theorem checked : ∀ i : Fin {j+1}, check {h} table i.val = true := by','  intro i']+proofs+['  omega']
    lines+=[
        f'theorem result : packed {h} (-1) 0 31 = {hex(v)} := by',
        f'  exact (sound (by decide) checked {j} (by decide)).symm',
        '#print axioms result','end '+ns]
    Path(f'Uniform2754ChainLateProofH{h}.lean').write_text('\n'.join(lines)+'\n')


for h in range(2,12):generate(h)
"""Audit all relevant coefficients against the independent interval sweep."""
from pathlib import Path
import re
import deep_shapes as ds
ds.K=30
ds.B=300
ds.MASK=(1<<((ds.K+1)*ds.B))-1
ds.profile.cache_clear()
values={}
heights=range(2,12)
for h in heights:
    source=Path(f'Uniform2754ChainLateProofH{h}.lean').read_text()
    value=int(re.search('31 = (0x[0-9a-f]+)',source)[1],16)
    old=ds.profile(h,False,0,0)
    assert [value>>(112*m)&((1<<112)-1) for m in range(31)]==[v+int(m==2) for m,v in enumerate(old)]
    values[h]=value
print('310 coefficients matched after excluding the unique pair at each height')
ns='Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount'
lines=[f'import Uniform2754ChainLateProofH{h}'for h in heights]
lines+=['namespace '+ns,'open Finset','set_option maxRecDepth 16000','def lookup : ℕ → ℕ']
lines+=[f'  | {h} => {hex(values[h])}'for h in heights]
lines+=['''  | _ => 0

theorem lookup_ok (h : ℕ) (lo : 2 ≤ h) (hi : h ≤ 11) :
    packed h (-1) 0 31 = lookup h := by
  interval_cases h''']
lines+=[f'  · exact H{h}.result'for h in heights]
lines+=['''
def shapeCount (h m : ℕ) := digit (lookup h) m

theorem shapeBound (h m : ℕ) (lo : 2 ≤ h) (hi : h ≤ 11) (hm : m ≤ 30) :
    (templates h m).card ≤ shapeCount h m := by
  have a := general h m hi hm
  rw [lookup_ok h lo hi] at a
  exact a

theorem folded : (∑ m ∈ Icc 11 30, (templates 5 m).card) ≤ 3649 := by
  refine le_trans (b := ∑ m ∈ Icc 11 30, shapeCount 5 m)
    (sum_le_sum (fun m hm => shapeBound 5 m (by decide) (by decide) (mem_Icc.mp hm).2)) ?_
  decide +kernel
#print axioms shapeBound
#print axioms folded''','end '+ns]
Path('Uniform2754ChainLateProofProfiles.lean').write_text('\n'.join(lines)+'\n')
