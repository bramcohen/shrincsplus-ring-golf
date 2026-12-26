import Uniform2752FinalPFunded
import Uniform2752FinalPPoint2752

/-! Statement and proofs; built by the lead before landing.

Numeric check `ValidAt` (Uniform2752FinalPFunded) at the 2,752 scan point `point2752` (K = 5713, `P.h = 197`) with `cap = 15000`,
`heavy = 3200`, `lin = 40000`. At `cap = 22451` conjunct 7 of `Funded.valid` is false (pdiag, and an independent hand check:
at K = 5713 `cutoff` exceeds `base`, `meanCap`'s max moves to the `lin` branch and the `shift` term jumps from about 4.5e-9 to
about 7e-3); the largest `cap` that restores all nine rows is about 15,500 (row `tightH` binding), and no `lin` does. This file is
the instance at `cap = 15000`, if it holds. Structure and method as in Uniform2752FinalPFundedPoint3: local defs copied verbatim
from the old Windows and Valid files with only `ratio` replaced by `5713/4002` (`cutoff5713`, `meanCap5713`, `cap5713` = 15000,
`pooled5713`, `availableOld5713`, `riskOld5713`, `xOld5713`, `vOld5713`, `costOld5713`), the nine-row `decide +kernel` proof
`validOld5713`, bridge lemmas to the P forms by `unfold`/`rw`/`norm_num`, and `validAt_point2752_cap15000 : ValidAt point2752
15000 3200 40000`. Named hypotheses: none. Joint satisfiability: `point2752` and the nine rows are closed literals. This is a
numeric check and it may be false: a failing row is the finding. `cap = 15000` is NOT a claim about the candidate's ledger: whether
its tables meet `a + d <= 15000` is the separate numeric bill. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedPoint4
section Block1
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)

def cutoff5713 : ℚ := 5713/4002 * Moment.width
def meanCap5713 (r : ℚ) := max (base - cutoff5713) (r*40000/10^6)
def cap5713 : ℚ := 15000
def pooled5713 (r : ℚ) := (cap5713*r + 3200*(r*r-r))/10^6

def availableOld5713 (w : Row) (r : ℚ) := pooled5713 r + shift cutoff5713 (meanCap5713 r) + Cap.F w * 2^127

theorem ratio_point2752 : Alias29.Draw2754P.ratio point2752 = 5713/4002 := by
  unfold Alias29.Draw2754P.ratio
  rw [point2752_K]
  norm_num

theorem cutoff_point2752 : Alias29.Draw2754P.cutoff point2752 = cutoff5713 := by
  unfold Alias29.Draw2754P.cutoff cutoff5713
  rw [ratio_point2752]

theorem pooled_point2752 (r : ℚ) : Alias29.Draw2754P.pooled 15000 3200 r = pooled5713 r := by
  unfold Alias29.Draw2754P.pooled pooled5713 cap5713
  try norm_num

theorem meanCap_point2752 (r : ℚ) : Alias29.Draw2754P.meanCap point2752 40000 r = meanCap5713 r := by
  unfold Alias29.Draw2754P.meanCap meanCap5713
  rw [cutoff_point2752]

theorem available_point2752 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.available point2752 15000 3200 40000 w r = availableOld5713 w r := by
  unfold Alias29.Draw2754P.available availableOld5713
  rw [meanCap_point2752, pooled_point2752, cutoff_point2752]

#print axioms ratio_point2752
#print axioms cutoff_point2752
#print axioms pooled_point2752
#print axioms meanCap_point2752
#print axioms available_point2752
end
end Block1

section Block2
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.Grid.Join.Measure
open PrefixMean (start)
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)

def riskOld5713 (w : Row) (r : ℚ) := Alt131.c + availableOld5713 w r/2^127 - floorQ
def xOld5713 (w : Row) (r : ℚ) := ((PrefixMean.start w).lo:ℚ)*riskOld5713 w r*(1+2*riskOld5713 w r)
def vOld5713 (w : Row) (r : ℚ) := floorQ+(1-l6 (xOld5713 w r))/(PrefixMean.start w).lo
def costOld5713 (w : Row) (r : ℚ) := biasFactor *
  (tier*(vOld5713 w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo

theorem validOld5713 (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    0 < (PrefixMean.start w).lo ∧ (PrefixMean.start w).lo ≤ w.lo ∧ 0 ≤ riskOld5713 w r ∧ riskOld5713 w r ≤ 1/2 ∧
    xOld5713 w r ≤ 1 ∧ 3*Alt131.c ≤ 5*vOld5713 w r ∧
    Primary.allowance*costOld5713 w r ≤ 1/2^127 := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem risk_point2752 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.risk point2752 15000 3200 40000 w r = riskOld5713 w r := by
  unfold Alias29.Draw2754P.Funded.risk riskOld5713
  rw [available_point2752]

theorem x_point2752 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.x point2752 15000 3200 40000 w r = xOld5713 w r := by
  unfold Alias29.Draw2754P.Funded.x xOld5713
  rw [risk_point2752]

theorem v_point2752 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.v point2752 15000 3200 40000 w r = vOld5713 w r := by
  unfold Alias29.Draw2754P.Funded.v vOld5713
  rw [x_point2752]

theorem costAt_point2752 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.costAt point2752 15000 3200 40000 w r = costOld5713 w r := by
  unfold Alias29.Draw2754P.Funded.costAt costOld5713
  rw [v_point2752]

theorem validAt_point2752_cap15000 : Alias29.Draw2754P.Funded.ValidAt point2752 15000 3200 40000 := by
  intro w r h
  rw [risk_point2752, x_point2752, v_point2752, costAt_point2752]
  exact validOld5713 w r h

#print axioms validOld5713
#print axioms validAt_point2752_cap15000
end
end Block2
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedPoint4
