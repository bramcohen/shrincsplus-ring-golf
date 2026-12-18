import Runner
namespace Short2755.Primary.Grid.Join.CoverageSplit
open ShrincsGolfCandidate.CodeW Shared Windows Credit Coverage
noncomputable section
set_option maxHeartbeats 6000000

theorem lowPrice :
    (6/1000:ℚ)/(4*d .equal)*(45/100) ≤ 974400/10^9 := by decide +kernel

-- Both high histories and the unpriced part of the restored bill
-- draw from the same leftover amount. No independent reserve for either.
theorem menuPayment {w : Row} (hw : w ∈ tightTable) (a : Plan)
    (pick : (l : Labelled) → Pth l.width) {base left : ℤ}
    (option : (base,left) ∈ schedule w) (booked : ℚ)
    (fixed : booked ≤ (base:ℚ)/10^9 * (part true w).m)
    (light : a.sumBill lightBill ≤ 45/100 * (part true w).m)
    (joint : a.sumBill (highBill pick) + a.sumBill restored + a.extra - booked ≤
      ((left:ℚ)-974400)/10^9 * (part true w).m) :
    a.rows ≤ Flex.active w - a.extra := by
  have hd := (repricing .equal).1
  have k := mul_le_mul_of_nonneg_left light
    (show 0 ≤ (6:ℚ)/1000/(4*d .equal) by positivity)
  have c := mul_le_mul_of_nonneg_right lowPrice (targets w hw).1
  have fit := funds hw option fixed (le_refl _)
  linarith only [thresholdRows a pick,k,c,fit,joint]
#print axioms menuPayment
end
end Short2755.Primary.Grid.Join.CoverageSplit
