import Uniform2752FinalPFunded
import Uniform2752FinalPPoint2752

/-! Statement and proofs; built by the lead before landing.

Numeric check `ValidAt` (Uniform2752FinalPFunded) at the 2,752 scan point `point2752` (K = 5713, `P.h = 197`) with the old
parameters `cap = 22451`, `heavy = 3200`, `lin = 40000`; replaces Uniform2752FinalPFundedPoint2. In that file the nine-row
`decide +kernel` ran on terms built from `Draw2754P.pooled`, `shift cutoffLit ...` and `Cap.F w * 2^127`, and the kernel
stuck at the Decidable match `(riskL tightG 1).blt 0`, while the old `Draw2754.Funded.valid` (Uniform2754HeaderValid.lean:17-22)
evaluates. This file therefore evaluates only copies of the OLD definitions.

Structure (namespace `Draw2754P.FundedPoint3`):
* Block 1: local defs copied verbatim from Uniform2754HeaderWindows.lean:10-18 (`cutoff`, `meanCap`, `cap`, `pooled`,
  `available`) with ONLY `ratio` (= `Reentry.Uniform2754.scale = 4379/4002`, Uniform2754Margin.lean:9) replaced by the literal
  `5713/4002`: `cutoff5713`, `meanCap5713`, `cap5713`, `pooled5713`, `availableOld5713`. `cap`, `heavy`, `lin` stay the old
  literals `22451`, `3200`, `40000`; `Moment.width` is spelled as in the old `cutoff`.
* Block 2: `riskOld5713`, `xOld5713`, `vOld5713`, `costOld5713`, copies of Uniform2754HeaderValid.lean:11-16 on `availableOld5713`,
  and `validOld5713`, the nine-row proof with the SAME shape as the old `Funded.valid` (rcases of the nine rows, then
  `decide +kernel`).
* Bridge to the P forms, proved by `unfold`/`rw`/`norm_num` only (no `rfl`, no `decide`, nothing the kernel evaluates):
  `ratio_point2752`, `cutoff_point2752`, `pooled_point2752`, `meanCap_point2752`, `available_point2752` (for a general row),
  `risk/x/v/costAt_point2752`, and `validAt_point2752 : ValidAt point2752 22451 3200 40000`.
* Sanity check at the 2,754 reference point `point2754 = ⟨151, _, 75723, _⟩` (K = 29*151 = 4379): `ratio_point2754`,
  `cutoff_point2754`, `available_point2754`, `risk/x/v/costAt_point2754` and `validAt_point2754`, a corollary of the old
  `Draw2754.Funded.valid`.

This is a numeric check at K = 5713 and it may be false. If the kernel reports a failing row, that row and the numbers are the
finding. Constants that became functions of the point: `ratio`, `cutoff`, `meanCap`, `available`, `risk`, `x`, `v`, `costAt`
(at K = 5713 they are the literal defs above). Literals: the nine rows, `22451`, `3200`, `40000`, `4002`, `5713`,
`Moment.width`, `Alt131.c`, `floorQ`, `tier`, `Primary.allowance`. Named hypotheses: none (no acceptance-interval item;
`InScanH 5713 point2752` is `point2752_inScan`). Joint satisfiability: `point2752` and `point2754` are closed literals and
`validAt_point2754` is the old `Funded.valid`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedPoint3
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
def cap5713 : ℚ := 22451
def pooled5713 (r : ℚ) := (cap5713*r + 3200*(r*r-r))/10^6

def availableOld5713 (w : Row) (r : ℚ) := pooled5713 r + shift cutoff5713 (meanCap5713 r) + Cap.F w * 2^127

theorem ratio_point2752 : Alias29.Draw2754P.ratio point2752 = 5713/4002 := by
  unfold Alias29.Draw2754P.ratio
  rw [point2752_K]
  norm_num

theorem cutoff_point2752 : Alias29.Draw2754P.cutoff point2752 = cutoff5713 := by
  unfold Alias29.Draw2754P.cutoff cutoff5713
  rw [ratio_point2752]

theorem pooled_point2752 (r : ℚ) : Alias29.Draw2754P.pooled 22451 3200 r = pooled5713 r := by
  unfold Alias29.Draw2754P.pooled pooled5713 cap5713

theorem meanCap_point2752 (r : ℚ) : Alias29.Draw2754P.meanCap point2752 40000 r = meanCap5713 r := by
  unfold Alias29.Draw2754P.meanCap meanCap5713
  rw [cutoff_point2752]

theorem available_point2752 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.available point2752 22451 3200 40000 w r = availableOld5713 w r := by
  unfold Alias29.Draw2754P.available availableOld5713
  rw [meanCap_point2752, pooled_point2752, cutoff_point2752]

/-- The 2,754 reference scan point: K = 29 * 151 = 4379. -/
def point2754 : _root_.Alias29.U2754.DigestP.Point := ⟨151, by decide, 75723, by decide⟩

theorem point2754_K : point2754.K = 4379 := by decide

theorem ratio_point2754 : Alias29.Draw2754P.ratio point2754 = Alias29.Draw2754.ratio := by
  unfold Alias29.Draw2754P.ratio Alias29.Draw2754.ratio Alias29.Reentry.Uniform2754.scale
  rw [point2754_K]
  norm_num

theorem cutoff_point2754 : Alias29.Draw2754P.cutoff point2754 = Alias29.Draw2754.cutoff := by
  unfold Alias29.Draw2754P.cutoff Alias29.Draw2754.cutoff
  rw [ratio_point2754]

theorem available_point2754 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.available point2754 22451 3200 40000 w r = Alias29.Draw2754.available w r := by
  unfold Alias29.Draw2754P.available Alias29.Draw2754P.meanCap Alias29.Draw2754P.pooled
    Alias29.Draw2754.available Alias29.Draw2754.meanCap Alias29.Draw2754.pooled Alias29.Draw2754.cap
  rw [cutoff_point2754]

#print axioms ratio_point2752
#print axioms cutoff_point2752
#print axioms pooled_point2752
#print axioms meanCap_point2752
#print axioms available_point2752
#print axioms ratio_point2754
#print axioms cutoff_point2754
#print axioms available_point2754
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
    Alias29.Draw2754P.Funded.risk point2752 22451 3200 40000 w r = riskOld5713 w r := by
  unfold Alias29.Draw2754P.Funded.risk riskOld5713
  rw [available_point2752]

theorem x_point2752 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.x point2752 22451 3200 40000 w r = xOld5713 w r := by
  unfold Alias29.Draw2754P.Funded.x xOld5713
  rw [risk_point2752]

theorem v_point2752 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.v point2752 22451 3200 40000 w r = vOld5713 w r := by
  unfold Alias29.Draw2754P.Funded.v vOld5713
  rw [x_point2752]

theorem costAt_point2752 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.costAt point2752 22451 3200 40000 w r = costOld5713 w r := by
  unfold Alias29.Draw2754P.Funded.costAt costOld5713
  rw [v_point2752]

theorem validAt_point2752 : Alias29.Draw2754P.Funded.ValidAt point2752 22451 3200 40000 := by
  intro w r h
  rw [risk_point2752, x_point2752, v_point2752, costAt_point2752]
  exact validOld5713 w r h

theorem risk_point2754 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.risk point2754 22451 3200 40000 w r = Alias29.Draw2754.Funded.risk w r := by
  unfold Alias29.Draw2754P.Funded.risk Alias29.Draw2754.Funded.risk
  rw [available_point2754]

theorem x_point2754 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.x point2754 22451 3200 40000 w r = Alias29.Draw2754.Funded.x w r := by
  unfold Alias29.Draw2754P.Funded.x Alias29.Draw2754.Funded.x
  rw [risk_point2754]

theorem v_point2754 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.v point2754 22451 3200 40000 w r = Alias29.Draw2754.Funded.v w r := by
  unfold Alias29.Draw2754P.Funded.v Alias29.Draw2754.Funded.v
  rw [x_point2754]

theorem costAt_point2754 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.Funded.costAt point2754 22451 3200 40000 w r = Alias29.Draw2754.Funded.costAt w r := by
  unfold Alias29.Draw2754P.Funded.costAt Alias29.Draw2754.Funded.costAt
  rw [v_point2754]

theorem validAt_point2754 : Alias29.Draw2754P.Funded.ValidAt point2754 22451 3200 40000 := by
  intro w r h
  rw [risk_point2754, x_point2754, v_point2754, costAt_point2754]
  exact Alias29.Draw2754.Funded.valid w r h

#print axioms validOld5713
#print axioms validAt_point2752
#print axioms validAt_point2754
end
end Block2
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedPoint3
