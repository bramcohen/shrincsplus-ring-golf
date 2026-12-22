"""Late coefficient matrices, using one independently verified pair of rates per degree."""
from pathlib import Path
from Uniform2754ChainOrderedProofNativeTerminal import templates,coefficient
from math import factorial, ceil
from fractions import Fraction
import sys

header="""import Uniform2754ChainOrderedProofNativeMoments
import Uniform2754ChainOrderedProofNativeLookup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 50000000
set_option maxRecDepth 18000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Census.Moments
"""
footer="""end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending.Invoice
"""
def ratio(f):
    return str(f.numerator) if f.denominator==1 else f'{f.numerator}/{f.denominator}'
def generate(t):
    p=t-1
    cap=2**(45-t)+1
    g=header
    g+=f"""def data{t} (d a r : ℕ) : ℕ :=
  match d,a,r with
"""
    for m in range(3,cap+1):
        for a in range(5):
            for r in range(5-a):
                g+=f'  | {m},{a},{r} => {hex(ceil(coefficient(t,m,a,r)*2**72))}\n'
    g+=f"  | _,_,_ => 0\n\ndef chart{t} (d a r : ℕ) := if 4 < a+r then 0 else data{t} d a r\n"
    for m in range(3,cap+1):
        d=templates(t,m)
        w=factorial(m)*(2 if m>=11 else 1)
        x=w*sum(d.values())
        y=Fraction(w*sum((1<<i)*z for (i,q),z in d.items()),1<<(44-t))
        g+=f"""
theorem values{t}d{m} : Census.Moments.first {p} {m}={ratio(x)} ∧
    Census.Moments.second {p} {m}={ratio(y)} := by decide +kernel
theorem exact{t}d{m} (a r : ℕ) (h : a+r≤4) :
    chart{t} {m} a r=Census.Packed.price (2^72) {p} {m} a r := by
  rw [Census.Packed.price,lateEq _ _ _ _ (by decide),latePrice,values{t}d{m}.1,values{t}d{m}.2]
  have all : ∀ x ∈ range 5, ∀ y ∈ range (5-x), chart{t} {m} x y=
      ⌈((2^72:ℕ):ℚ)*({ratio(x)}*Census.Moments.due {p} x y+{ratio(y)}*Census.Moments.due {p} (x+1) y)⌉₊ := by decide +kernel
  exact all a (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))
"""
    g+=f"""
theorem audit{t} : Audited {p} chart{t} := by
  intro j hj a r _
  by_cases h : 4<a+r
  · rw [chart{t},if_pos h]
    simp [Census.Packed.price,Census.cut4 {p} j a r (by decide) h]
  have len : j ∈ Icc 3 {cap} := hj
  obtain ⟨l,u⟩ := mem_Icc.mp len
  interval_cases j
"""
    g+=''.join(f'  · exact exact{t}d{m} _ _ (by omega)\n' for m in range(3,cap+1))
    g+=f'#print axioms audit{t}\n'
    if t==41:
        for m in range(3,cap+1):
            old=f'Census.Moments.second {p} {m}='
            a=g.index(':= by decide +kernel',g.index(old))
            g=g[:a]+f''':= by
  rw [lowEq {p} {m} (by decide),highEq {p} {m} (by decide)]
  simp only [Census.Moments.low,Census.Moments.high,gatherEq]\n  decide +kernel'''+g[a+len(':= by decide +kernel'):]
    return g[len(header):]
if __name__=='__main__':
    for t in list(map(int,sys.argv[1:])) or [44,41]:
        days=[44,43,42] if t==44 else [t]
        Path(f'Uniform2754ChainOrderedProofNativeChart{t}.lean').write_text(('import Uniform2754ChainOrderedProofNativeEager\n' if t==41 else '')+header+''.join(generate(d) for d in days)+footer)
