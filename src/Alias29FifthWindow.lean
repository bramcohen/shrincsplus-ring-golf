import MomentGrid
namespace Short2755.Primary.RootGame.Moment.FifthWindow
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.Grid.Join.Measure
open PrefixMean (start)
variable (light : Bool)
def pooledRoom (w : Row) (r : ℚ) : ℚ :=
  let common := (if light then 22733 else 22732)*r + (r*r-r)*3200
  if w.cap = 611382492 then
    common - r*(1262530813/100000 + (if light then 2348 else 2293)) - r*r*(9101/100)
      + 1267759042/100000 + (if light then 235737594/100000 else 230248964/100000) + 2167/100 - r*(1336795/100000)
  else common
def room (w : Row) (r : ℚ) :=
  pooledRoom light w r / 10^6 + shift (94/100) (max (base-94/100) (r*40000/10^6))

def risk (w : Row) (r : ℚ) := Alt131.c + room light w r/2^127 - floorQ
def x (w : Row) (r : ℚ) := ((start w).lo:ℚ)*risk light w r*(1+2*risk light w r)
def v (w : Row) (r : ℚ) := floorQ+(1-l6 (x light w r))/(start w).lo
def costAt (w : Row) (r : ℚ) := biasFactor *
  (tier*(v light w r+PrefixMean.fee w)+half131+Windows.residual/(start w).lo)+floorQ/(start w).lo

theorem valid (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    0 < (start w).lo ∧ (start w).lo ≤ w.lo ∧ 0 ≤ risk light w r ∧ risk light w r ≤ 1/2 ∧
    x light w r ≤ 1 ∧ 3*Alt131.c ≤ 5*v light w r ∧
    Primary.allowance*costAt light w r ≤ 1/2^127 := by
  cases light <;> simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h <;>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
#print axioms valid
end
end Short2755.Primary.RootGame.Moment.FifthWindow
