"""Rebuild the three rolling ledgers from the public rank and interval tables."""
from Uniform2754RimArithmeticEnd import read
from fractions import Fraction
from math import comb
from pathlib import Path
import math
import struct

r = [Fraction(x) for x in struct.unpack('<6241d',Path('pack_rank_terminal.bin').read_bytes())]
Q=2**128
def tune(v,order=range(8),width=8):
 curves=[]
 for c in range(79):
  prices=[math.floor(Q*math.factorial(j)*r[79*c+j]/256**j) for j in range(min(width,79-c))]
  H=[math.ceil(Q*v[c,h]) for h in range(79-c)]
  def calc(h):return sum(p*comb(h,j) for j,p in enumerate(prices))
  assert all(calc(h)>=w for h,w in enumerate(H))
  for j in order:
   if j>=len(prices):continue
   delta=min((calc(h)-w)//comb(h,j) for h,w in enumerate(H) if h>=j)
   prices[j]=max(0,prices[j]-delta)
  assert all(calc(h)>=w for h,w in enumerate(H))
  curves.append(prices)
 return curves

def table(a):
 return '[\n  '+',\n  '.join(str(l) for l in a)+']'
for depth, width in ((2, 9), (3, 8)):
    rows = read(Path(f"Uniform2754HighSourceRollingBounds78_{depth}_8.csv"))
    v = {(i, j): x for i, row in enumerate(rows) for j, x in enumerate(row)}
    p = tune(v, range(width), width)
    u = [[math.ceil(Q * x) for x in row] for row in rows]
    prefix = "sparse" if depth == 2 else ""
    def label(name):
        return prefix + name[0].upper() + name[1:] if prefix else name

    t=f'''import Uniform2754HighSourceRollingSeal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 29000

def {label('receipt')} : Ledger := {table(u)}

def {label('tuned')} : Ledger := {table(p)}

theorem {label('tested')} : certified 78 {label('receipt')} {label('tuned')} = true := by decide +kernel

theorem {label('priceTest')} (k h : ℕ) (q : k+h≤78) :
    limit {label('receipt')} k h ≤ charge radius (fun j => j.factorial * prices {label('tuned')} (terminal k j)) h :=
  charged {label('tested')} k h q
#print axioms {label('tested')}
#print axioms {label('priceTest')}
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
'''
    suffix = "SparseBook" if prefix else "Book"
    Path(f"Uniform2754HighSourceRolling{suffix}.lean").write_text(t)

data=struct.unpack('<6241d',Path('pack_rank_terminal.bin').read_bytes())
def exact(i):
 y=Fraction(data[i])*2**128
 assert y.denominator==1 and y>=0
 return y.numerator
rows=[[exact(c*79+h) for h in range(79-c)]for c in range(79)]
q='[\n  '+',\n  '.join(map(str,rows))+']'
s='''import Uniform2754HighSourceRollingDyadic
import Uniform2754HighSourceRollingBook
import Uniform2754HighSourceRollingSparseBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 22000

def archive : Ledger := '''+q+'''

theorem twoCovered : coverAll sparseTuned archive=true := by decide +kernel
theorem threeCovered : coverAll tuned archive=true := by decide +kernel

theorem noLoss {x : Ledger} (choice : x=sparseTuned ∨ x=tuned)
    (u : Joint.Query) (hu : u.grant.ok) (p : ℕ → ℚ) (pp : ∀ i,0≤p i)
    (L : List Step) {H : ℕ} (small : H ≤ 78) (k : ℕ) :
    Return.score u p (Joint.packed (project (run L (prices x)) H k)) ≤
    Return.score u p (Joint.packed (project (run L (seed (limit archive))) H k)) := by
  apply coveredScore _ u hu p pp L small k
  rcases choice with rfl|rfl
  · exact twoCovered
  exact threeCovered
#print axioms twoCovered
#print axioms threeCovered
#print axioms noLoss
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
'''
Path('Uniform2754HighSourceRollingArchive.lean').write_text(s)
