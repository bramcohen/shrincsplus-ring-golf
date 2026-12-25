import Uniform2752FinalPFunded
import Uniform2752FinalPPoint2752

/-! Statement and proofs; built by the lead before landing.

Numeric check `ValidAt` (Uniform2752FinalPFunded) at the 2,752 scan point `point2752` (K = 5713, `P.h = 197`) with the old
parameters `cap = 22451`, `heavy = 3200`, `lin = 40000`; replaces Uniform2752FinalPFundedPoint, whose `decide +kernel` got
stuck at `(risk point2752 22451 3200 40000 tightG 1).blt 0` because the P-terms (`ratio P = P.K/4002` through `Point.K`,
`cutoff P`, `meanCap P`, `available P`) do not reduce to a closed rational in the kernel.

Repair, in this order (namespace `Draw2754P.FundedPoint`, then `Draw2754P.Funded`):
* `ratio_point2752 : ratio point2752 = 5713/4002` (from `point2752_K`, Uniform2752FinalPPoint2752; `ratio P = P.K/4002`,
  Uniform2754DrawPScale.lean:14); `width_eq : Moment.width = 78/100` (MomentGrid.lean:13);
  `cutoff_point2752 : cutoff point2752 = cutoffLit` with `cutoffLit = 5713/4002 * Moment.width`.
* `availableLit w r`: the body of `available` (Uniform2754HeaderPWindows.lean:17) with the cutoff the closed literal
  `cutoffLit` and `cap heavy lin` the literals `22451 3200 40000`, the same shape as the old closed `Draw2754.available`
  (Uniform2754HeaderWindows.lean:18). `available_point2752 : available point2752 22451 3200 40000 w r = availableLit w r`
  for a GENERAL row (w,r). Then `risk/x/v/costAt point2752 22451 3200 40000 w r` equal `riskL/xL/vL/costL w r`, built on
  `availableLit` only.
* `validLit`: the nine-row `decide +kernel` of the old `Funded.valid` (Uniform2754HeaderValid.lean:17-23) on the closed
  definitions; `validAt_point2752` follows by rewriting with the equalities above.
* Sanity check at the 2,754 reference point: `point2754 = ⟨151, _, 75723, _⟩` (K = 29*151 = 4379; `fit` by `decide`; T does
  not enter any statement). `ratio_point2754 : ratio point2754 = Draw2754.ratio` (= `Reentry.Uniform2754.scale = 4379/4002`),
  `available_point2754 : available point2754 22451 3200 40000 w r = Draw2754.available w r`, and
  `validAt_point2754 : ValidAt point2754 22451 3200 40000` as a corollary of the old `Draw2754.Funded.valid`; this shows
  the closed forms reproduce the old statement.

This is a numeric check at K = 5713 and it may be false. If the kernel reports a failing row, that row and the numbers
are the finding, not an error in the statement. The K-dependent part of `available` is `shift (cutoff P) (meanCap P ..)`;
`pooled` and `Cap.F w * 2^127` do not depend on K.

Constants that became functions of `P`: `ratio`, `cutoff`, `meanCap`, `available`, `risk`, `x`, `v`, `costAt`. Literals:
the nine rows, `22451`, `3200`, `40000`, `4002`, `Moment.width = 78/100`, `Alt131.c`, `floorQ`, `tier`, `Primary.allowance`.
Named hypotheses: none (no acceptance-interval item; `InScanH 5713 point2752` is `point2752_inScan`). Joint satisfiability:
`point2752` and `point2754` are closed literals, and `validAt_point2754` is the old `Funded.valid`. -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedPoint
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)

theorem ratio_point2752 : Alias29.Draw2754P.ratio point2752 = 5713/4002 := by
  unfold Alias29.Draw2754P.ratio
  rw [point2752_K]
  norm_num

theorem width_eq : Moment.width = 78/100 := rfl

def cutoffLit : ℚ := 5713/4002 * Moment.width

theorem cutoff_point2752 : Alias29.Draw2754P.cutoff point2752 = cutoffLit := by
  unfold Alias29.Draw2754P.cutoff cutoffLit
  rw [ratio_point2752]

def availableLit (w : Row) (r : ℚ) : ℚ :=
  Alias29.Draw2754P.pooled 22451 3200 r + shift cutoffLit (max (base - cutoffLit) (r*40000/10^6)) + Cap.F w * 2^127

theorem available_point2752 (w : Row) (r : ℚ) :
    Alias29.Draw2754P.available point2752 22451 3200 40000 w r = availableLit w r := by
  unfold Alias29.Draw2754P.available Alias29.Draw2754P.meanCap availableLit
  rw [cutoff_point2752]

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
#print axioms available_point2752
#print axioms ratio_point2754
#print axioms available_point2754
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedPoint

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.Funded
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.Grid.Join.Measure
open PrefixMean (start)
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752)
open Alias29.Draw2754P.FundedPoint (point2754 availableLit available_point2752 available_point2754)

def riskL (w : Row) (r : ℚ) := Alt131.c + availableLit w r/2^127 - floorQ
def xL (w : Row) (r : ℚ) := ((PrefixMean.start w).lo:ℚ)*riskL w r*(1+2*riskL w r)
def vL (w : Row) (r : ℚ) := floorQ+(1-l6 (xL w r))/(PrefixMean.start w).lo
def costL (w : Row) (r : ℚ) := biasFactor *
  (tier*(vL w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo

theorem risk_point2752 (w : Row) (r : ℚ) : risk point2752 22451 3200 40000 w r = riskL w r := by
  unfold risk riskL
  rw [available_point2752]

theorem x_point2752 (w : Row) (r : ℚ) : x point2752 22451 3200 40000 w r = xL w r := by
  unfold x xL
  rw [risk_point2752]

theorem v_point2752 (w : Row) (r : ℚ) : v point2752 22451 3200 40000 w r = vL w r := by
  unfold v vL
  rw [x_point2752]

theorem costAt_point2752 (w : Row) (r : ℚ) : costAt point2752 22451 3200 40000 w r = costL w r := by
  unfold costAt costL
  rw [v_point2752]

theorem validLit (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) :
    0 < (PrefixMean.start w).lo ∧ (PrefixMean.start w).lo ≤ w.lo ∧ 0 ≤ riskL w r ∧ riskL w r ≤ 1/2 ∧
    xL w r ≤ 1 ∧ 3*Alt131.c ≤ 5*vL w r ∧
    Primary.allowance*costL w r ≤ 1/2^127 := by
  simp only [AllRows.rows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem validAt_point2752 : ValidAt point2752 22451 3200 40000 := by
  intro w r h
  rw [risk_point2752, x_point2752, v_point2752, costAt_point2752]
  exact validLit w r h

theorem risk_point2754 (w : Row) (r : ℚ) :
    risk point2754 22451 3200 40000 w r = Alias29.Draw2754.Funded.risk w r := by
  unfold risk Alias29.Draw2754.Funded.risk
  rw [available_point2754]

theorem x_point2754 (w : Row) (r : ℚ) :
    x point2754 22451 3200 40000 w r = Alias29.Draw2754.Funded.x w r := by
  unfold x Alias29.Draw2754.Funded.x
  rw [risk_point2754]

theorem v_point2754 (w : Row) (r : ℚ) :
    v point2754 22451 3200 40000 w r = Alias29.Draw2754.Funded.v w r := by
  unfold v Alias29.Draw2754.Funded.v
  rw [x_point2754]

theorem costAt_point2754 (w : Row) (r : ℚ) :
    costAt point2754 22451 3200 40000 w r = Alias29.Draw2754.Funded.costAt w r := by
  unfold costAt Alias29.Draw2754.Funded.costAt
  rw [v_point2754]

theorem validAt_point2754 : ValidAt point2754 22451 3200 40000 := by
  intro w r h
  rw [risk_point2754, x_point2754, v_point2754, costAt_point2754]
  exact Alias29.Draw2754.Funded.valid w r h

#print axioms validAt_point2752
#print axioms validAt_point2754
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.Funded
