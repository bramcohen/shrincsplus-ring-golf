import Uniform2752FinalPFundedOffPointA
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointG
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Moment CellChoice.Prefix
open Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointA
noncomputable section
set_option maxHeartbeats 180000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
open _root_.Short2755.Primary.RootGame.Alias29.External.Final2754P.Interval (point2752 point2752_K)
def meanCapG (lin r : ℚ) : ℚ := max (base - cutoff5713) (r*lin/10^6)
def availG (cap heavy lin Lw D F : ℚ) (w : Row) (r : ℚ) : ℚ :=
 (cap*r + heavy*(r*r-r))/10^6 + shift D (meanCapG lin r) + Cap.F w * 2^127
  + F*(cutoff5713/D - 1)*(r*Lw)/10^6
def riskG (cap heavy lin Lw D F : ℚ) (w : Row) (r : ℚ) : ℚ :=
 Alt131.c + availG cap heavy lin Lw D F w r/2^127 - floorQ
def xG (cap heavy lin Lw D F : ℚ) (w : Row) (r : ℚ) : ℚ :=
 ((PrefixMean.start w).lo:ℚ)*riskG cap heavy lin Lw D F w r*(1+2*riskG cap heavy lin Lw D F w r)
def vG (cap heavy lin Lw D F : ℚ) (w : Row) (r : ℚ) : ℚ :=
 floorQ+(1-l6 (xG cap heavy lin Lw D F w r))/(PrefixMean.start w).lo
def costG (cap heavy lin Lw D F : ℚ) (w : Row) (r : ℚ) : ℚ := biasFactor *
 (tier*(vG cap heavy lin Lw D F w r+PrefixMean.fee w)+half131+Windows.residual/(PrefixMean.start w).lo)+floorQ/(PrefixMean.start w).lo
def RowOkG (cap heavy lin Lw D F : ℚ) (w : Row) (r : ℚ) : Prop :=
 0 < (PrefixMean.start w).lo ∧ (PrefixMean.start w).lo ≤ w.lo ∧
 0 ≤ riskG cap heavy lin Lw D F w r ∧ riskG cap heavy lin Lw D F w r ≤ 1/2 ∧
 xG cap heavy lin Lw D F w r ≤ 1 ∧ 3*Alt131.c ≤ 5*vG cap heavy lin Lw D F w r ∧
 Primary.allowance*costG cap heavy lin Lw D F w r ≤ 1/2^127
theorem rowOkG_G : RowOkG 21150 1150 40000 19573 (953/1000) (36/100) tightG (1) := by
 unfold RowOkG
 decide +kernel
theorem rowOkG_H : RowOkG 21150 1150 40000 19573 (95/100) (36/100) tightH (1011/1000) := by
 unfold RowOkG
 decide +kernel
theorem rowOkG_I : RowOkG 21150 1150 40000 19573 (956/1000) (36/100) tightI (1035/1000) := by
 unfold RowOkG
 decide +kernel
theorem rowOkG_J : RowOkG 21150 1150 40000 19573 (973/1000) (36/100) tightJ (1093/1000) := by
 unfold RowOkG
 decide +kernel
theorem rowOkG_K : RowOkG 21150 1150 40000 19573 (944/1000) (36/100) tightK (1222/1000) := by
 unfold RowOkG
 decide +kernel
theorem rowOkG_L : RowOkG 21150 1150 40000 19573 cutoff5713 (36/100) tightL (1464/1000) := by
 unfold RowOkG
 decide +kernel
theorem rowOkG_M : RowOkG 21150 1150 40000 19573 cutoff5713 (36/100) tightM (1884/1000) := by
 unfold RowOkG
 decide +kernel
theorem rowOkG_N : RowOkG 21150 1150 40000 19573 cutoff5713 (36/100) tightN (2425/1000) := by
 unfold RowOkG
 decide +kernel
theorem rowOkG_O : RowOkG 21150 1150 40000 19573 cutoff5713 (36/100) tightO (3114/1000) := by
 unfold RowOkG
 decide +kernel
theorem pooled_pointG (cap heavy r : ℚ) :
  Alias29.Draw2754P.pooled cap heavy r = (cap*r + heavy*(r*r-r))/10^6 := by
 unfold Alias29.Draw2754P.pooled
 try norm_num
theorem meanCap_pointG (lin r : ℚ) : Alias29.Draw2754P.meanCap point2752 lin r = meanCapG lin r := by
 unfold Alias29.Draw2754P.meanCap meanCapG
 rw [cutoff_point2752]
theorem availableOff_pointG (cap heavy lin Lw d f : ℚ) (w : Row) (r : ℚ) :
  Alias29.Draw2754P.availableOff point2752 d f Lw cap heavy lin w r = availG cap heavy lin Lw d f w r := by
 unfold Alias29.Draw2754P.availableOff availG
 rw [meanCap_pointG, pooled_pointG, cutoff_point2752]
theorem risk_pointOffG (cap heavy lin Lw : ℚ) (D F : Row → ℚ) (w : Row) (r : ℚ) :
  Alias29.Draw2754P.FundedOff.risk point2752 D F Lw cap heavy lin w r = riskG cap heavy lin Lw (D w) (F w) w r := by
 unfold Alias29.Draw2754P.FundedOff.risk riskG
 rw [availableOff_pointG]
theorem x_pointOffG (cap heavy lin Lw : ℚ) (D F : Row → ℚ) (w : Row) (r : ℚ) :
  Alias29.Draw2754P.FundedOff.x point2752 D F Lw cap heavy lin w r = xG cap heavy lin Lw (D w) (F w) w r := by
 unfold Alias29.Draw2754P.FundedOff.x xG
 rw [risk_pointOffG]
theorem v_pointOffG (cap heavy lin Lw : ℚ) (D F : Row → ℚ) (w : Row) (r : ℚ) :
  Alias29.Draw2754P.FundedOff.v point2752 D F Lw cap heavy lin w r = vG cap heavy lin Lw (D w) (F w) w r := by
 unfold Alias29.Draw2754P.FundedOff.v vG
 rw [x_pointOffG]
theorem costAt_pointOffG (cap heavy lin Lw : ℚ) (D F : Row → ℚ) (w : Row) (r : ℚ) :
  Alias29.Draw2754P.FundedOff.costAt point2752 D F Lw cap heavy lin w r = costG cap heavy lin Lw (D w) (F w) w r := by
 unfold Alias29.Draw2754P.FundedOff.costAt costG
 rw [v_pointOffG]
theorem valid_of_rowOkG (cap heavy lin Lw : ℚ) (D F : Row → ℚ) (w : Row) (r : ℚ)
  (h : RowOkG cap heavy lin Lw (D w) (F w) w r) :
  0 < (PrefixMean.start w).lo ∧ (PrefixMean.start w).lo ≤ w.lo ∧
  0 ≤ Alias29.Draw2754P.FundedOff.risk point2752 D F Lw cap heavy lin w r ∧
  Alias29.Draw2754P.FundedOff.risk point2752 D F Lw cap heavy lin w r ≤ 1/2 ∧
  Alias29.Draw2754P.FundedOff.x point2752 D F Lw cap heavy lin w r ≤ 1 ∧
  3*Alt131.c ≤ 5*Alias29.Draw2754P.FundedOff.v point2752 D F Lw cap heavy lin w r ∧
  Primary.allowance*Alias29.Draw2754P.FundedOff.costAt point2752 D F Lw cap heavy lin w r ≤ 1/2^127 := by
 rw [risk_pointOffG, x_pointOffG, v_pointOffG, costAt_pointOffG]
 exact h
#print axioms pooled_pointG
#print axioms meanCap_pointG
#print axioms availableOff_pointG
#print axioms risk_pointOffG
#print axioms x_pointOffG
#print axioms v_pointOffG
#print axioms costAt_pointOffG
#print axioms valid_of_rowOkG
#print axioms rowOkG_G
#print axioms rowOkG_H
#print axioms rowOkG_I
#print axioms rowOkG_J
#print axioms rowOkG_K
#print axioms rowOkG_L
#print axioms rowOkG_M
#print axioms rowOkG_N
#print axioms rowOkG_O
end
end Short2755.Primary.RootGame.Alias29.Draw2754P.FundedOffPointG
