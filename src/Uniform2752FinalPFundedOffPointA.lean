import Uniform2752FinalPFundedOffset
import Uniform2752FinalPPoint2752

/-! Statement and proofs; built by the lead before landing.

Module A of the numeric check of `Draw2754P.FundedOff.ValidAtOff` (Uniform2752FinalPFundedOffset) at the 2,752 scan point
`point2752` (K = 5713, `P.h = 197`) with `cap = 21423`, `heavy = 1850`, `lin = 40000`, `L = 19573` and `F = 28/100` for every row.
This module proves the seven-conjunct row condition `RowOk D F w r` for the rows G, H, I, J, L, M, N, O, one theorem per row,
and the bridge from `RowOk` to the conjunction body of `ValidAtOff`. The final `ValidAtOff point2752 D F 19573 21423 1850 40000`
is NOT stated here: it needs row K and belongs to module B. Row K (`tightK`) is left out because its offset `D` is still being
searched (candidates 944/1000, 93/100, 96/100); no statement about K is made.

ADAPTED from Uniform2752FinalPFundedPoint4 (local literal defs `cutoff5713`, `meanCap5713`, `pooled`/`available` chain, the
`decide +kernel` row proofs, and bridge lemmas to the P forms by `unfold`/`rw`) and from Uniform2752FinalPDiagOff3 / DiagOff4
(literal chain `availOff/riskO/xO/vO/costO`).

Changes against FundedPoint4: (1) `cap = 21423`, `heavy = 1850`, `lin = 40000`, `L = 19573` are baked into the literal defs
(FundedPoint4 bakes 15000 and 3200); (2) the offset chain replaces `available` by `availOld D F`, whose last summand is
`F*(cutoff5713/D - 1)*(r*19573)/10^6` and whose shift is `shift D (meanCap5713 r)`; `D F : ℚ` stay scalar parameters of the
literal defs; (3) the nine-row `rcases` proof becomes eight single-row theorems (`rowOk_G .. rowOk_J`, `rowOk_L .. rowOk_O`),
each `RowOk <D> (28/100) tightX <r>` by `decide +kernel`, so that no single kernel call carries several rows; (4) the bridge
lemmas (`risk_pointOff`, `x_pointOff`, `v_pointOff`, `costAt_pointOff`) are generic in `D F : Row -> ℚ` and relate
`Draw2754P.FundedOff.risk/x/v/costAt point2752 D F 19573 21423 1850 40000` to the Old defs at `(D w) (F w)`; `valid_of_rowOk`
turns `RowOk (D w) (F w) w r` into the body of `ValidAtOff` at `(w, r)`.

Offsets: tightG 953/1000, tightH 95/100, tightI 956/1000, tightJ 973/1000, tightL .. tightO `cutoff5713`
(= `5713/4002 * Moment.width`), with `F = 28/100` everywhere; the ratios `r` are read from `AllRows.rows`: 1, 1011/1000, 1035/1000,
1093/1000, 1464/1000, 1884/1000, 2425/1000, 3114/1000. For `D = cutoff5713` the offset summand is `F*(c/c - 1)*.. = 0`, so
rows L to O are the same numbers primary's DiagOff4 observed (there with `D = 5713/4002*78/100`, `F = 0`; `Moment.width = 78/100`).

Numeric truth: the eight `rowOk_*` are observed true by primary's diagnostics at exactly these parameters (DiagOff3: G, H, I, J
pass at `<= 1/2^127`; DiagOff4: L, M, N, O pass). A failing row would be a finding, not an error in a statement.

Named hypotheses: none. Joint satisfiability: all statements are closed literals (the `valid_of_rowOk` bridge is generic in `D F`
with the single hypothesis `RowOk (D w) (F w) w r`, satisfiable by the row theorems below). -/

set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointA
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)

def cutoff5713 : ℚ := 5713/4002 * Moment.width
def meanCap5713 (r : ℚ) : ℚ := max (base - cutoff5713) (r*40000/10^6)
def availOld (D F : ℚ) (w : Row) (r : ℚ) : ℚ :=
  (21423*r + 1850*(r*r-r))/10^6 + shift D (meanCap5713 r) + Cap.F w * 2^127
    + F*(cutoff5713/D - 1)*(r*19573)/10^6
def riskOld5713 (D F : ℚ) (w : Row) (r : ℚ) : ℚ :=
  Alt131.c + availOld D F w r/2^127 - floorQ
def xOld5713 (D F : ℚ) (w : Row) (r : ℚ) : ℚ :=
  ((PrefixMean.start w).lo:ℚ)*riskOld5713 D F w r*(1+2*riskOld5713 D F w r)
def vOld5713 (D F : ℚ) (w : Row) (r : ℚ) : ℚ :=
  floorQ+(1-l6 (xOld5713 D F w r))/(PrefixMean.start w).lo
def costOld5713 (D F : ℚ) (w : Row) (r : ℚ) : ℚ := biasFactor *
  (tier*(vOld5713 D F w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo

def RowOk (D F : ℚ) (w : Row) (r : ℚ) : Prop :=
  0 < (PrefixMean.start w).lo ∧ (PrefixMean.start w).lo ≤ w.lo ∧
  0 ≤ riskOld5713 D F w r ∧ riskOld5713 D F w r ≤ 1/2 ∧
  xOld5713 D F w r ≤ 1 ∧ 3*Alt131.c ≤ 5*vOld5713 D F w r ∧
  Primary.allowance*costOld5713 D F w r ≤ 1/2^127

theorem rowOk_G : RowOk (953/1000) (28/100) tightG (1) := by
  unfold RowOk
  decide +kernel

theorem rowOk_H : RowOk (95/100) (28/100) tightH (1011/1000) := by
  unfold RowOk
  decide +kernel

theorem rowOk_I : RowOk (956/1000) (28/100) tightI (1035/1000) := by
  unfold RowOk
  decide +kernel

theorem rowOk_J : RowOk (973/1000) (28/100) tightJ (1093/1000) := by
  unfold RowOk
  decide +kernel

theorem rowOk_L : RowOk cutoff5713 (28/100) tightL (1464/1000) := by
  unfold RowOk
  decide +kernel

theorem rowOk_M : RowOk cutoff5713 (28/100) tightM (1884/1000) := by
  unfold RowOk
  decide +kernel

theorem rowOk_N : RowOk cutoff5713 (28/100) tightN (2425/1000) := by
  unfold RowOk
  decide +kernel

theorem rowOk_O : RowOk cutoff5713 (28/100) tightO (3114/1000) := by
  unfold RowOk
  decide +kernel

theorem ratio_point2752 : Alias29.Draw2754P.ratio point2752 = 5713/4002 := by
  unfold Alias29.Draw2754P.ratio
  rw [point2752_K]
  norm_num

theorem cutoff_point2752 : Alias29.Draw2754P.cutoff point2752 = cutoff5713 := by
  unfold Alias29.Draw2754P.cutoff cutoff5713
  rw [ratio_point2752]

theorem pooled_point2752 (r : ℚ) :
    Alias29.Draw2754P.pooled 21423 1850 r = (21423*r + 1850*(r*r-r))/10^6 := by
  unfold Alias29.Draw2754P.pooled
  try norm_num

theorem meanCap_point2752 (r : ℚ) : Alias29.Draw2754P.meanCap point2752 40000 r = meanCap5713 r := by
  unfold Alias29.Draw2754P.meanCap meanCap5713
  rw [cutoff_point2752]

theorem availableOff_point2752 (d f : ℚ) (w : Row) (r : ℚ) :
    Alias29.Draw2754P.availableOff point2752 d f 19573 21423 1850 40000 w r = availOld d f w r := by
  unfold Alias29.Draw2754P.availableOff availOld
  rw [meanCap_point2752, pooled_point2752, cutoff_point2752]

theorem risk_pointOff (D F : Row → ℚ) (w : Row) (r : ℚ) :
    Alias29.Draw2754P.FundedOff.risk point2752 D F 19573 21423 1850 40000 w r = riskOld5713 (D w) (F w) w r := by
  unfold Alias29.Draw2754P.FundedOff.risk riskOld5713
  rw [availableOff_point2752]

theorem x_pointOff (D F : Row → ℚ) (w : Row) (r : ℚ) :
    Alias29.Draw2754P.FundedOff.x point2752 D F 19573 21423 1850 40000 w r = xOld5713 (D w) (F w) w r := by
  unfold Alias29.Draw2754P.FundedOff.x xOld5713
  rw [risk_pointOff]

theorem v_pointOff (D F : Row → ℚ) (w : Row) (r : ℚ) :
    Alias29.Draw2754P.FundedOff.v point2752 D F 19573 21423 1850 40000 w r = vOld5713 (D w) (F w) w r := by
  unfold Alias29.Draw2754P.FundedOff.v vOld5713
  rw [x_pointOff]

theorem costAt_pointOff (D F : Row → ℚ) (w : Row) (r : ℚ) :
    Alias29.Draw2754P.FundedOff.costAt point2752 D F 19573 21423 1850 40000 w r = costOld5713 (D w) (F w) w r := by
  unfold Alias29.Draw2754P.FundedOff.costAt costOld5713
  rw [v_pointOff]

theorem valid_of_rowOk (D F : Row → ℚ) (w : Row) (r : ℚ) (h : RowOk (D w) (F w) w r) :
    0 < (PrefixMean.start w).lo ∧ (PrefixMean.start w).lo ≤ w.lo ∧
    0 ≤ Alias29.Draw2754P.FundedOff.risk point2752 D F 19573 21423 1850 40000 w r ∧
    Alias29.Draw2754P.FundedOff.risk point2752 D F 19573 21423 1850 40000 w r ≤ 1/2 ∧
    Alias29.Draw2754P.FundedOff.x point2752 D F 19573 21423 1850 40000 w r ≤ 1 ∧
    3*Alt131.c ≤ 5*Alias29.Draw2754P.FundedOff.v point2752 D F 19573 21423 1850 40000 w r ∧
    Primary.allowance*Alias29.Draw2754P.FundedOff.costAt point2752 D F 19573 21423 1850 40000 w r ≤ 1/2^127 := by
  rw [risk_pointOff, x_pointOff, v_pointOff, costAt_pointOff]
  exact h

#print axioms ratio_point2752
#print axioms cutoff_point2752
#print axioms pooled_point2752
#print axioms meanCap_point2752
#print axioms availableOff_point2752
#print axioms risk_pointOff
#print axioms x_pointOff
#print axioms v_pointOff
#print axioms costAt_pointOff
#print axioms valid_of_rowOk
#print axioms rowOk_G
#print axioms rowOk_H
#print axioms rowOk_I
#print axioms rowOk_J
#print axioms rowOk_L
#print axioms rowOk_M
#print axioms rowOk_N
#print axioms rowOk_O
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointA
