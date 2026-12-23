import Uniform2754LightCountBill
import Uniform2754LightPairedFold

/-! UNTESTED. Linearity permits a shared price evaluation after any finite collection of scaled arrival rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightCountBill

private theorem pass_expand (D R q k x y a c : ℕ) (T : ℕ → ℕ → ℕ) (W : Prices)
    (size : k+x ≤ q) :
    pass D R q k x y a c T W =
      ∑ n ∈ range (q-k-x+1), D^(q-n) * R^(q-(k+n)) *
        ∑ e ∈ range (n+1), T n e *
          W (min y (q-x-(k+n))) a (if min y (q-x-(k+n)) = 0 then 0 else c) n e := by
  have clear (v w : ℕ) : (if v = 0 then 0 else v * w) = v * w := by
    by_cases h : v = 0 <;> simp [h]
  simp only [_root_.Uniform2754.LightCountBill.pass, if_pos size, _root_.Uniform2754.LightBillFold.bill_eq _ _ _ _ _ _ size,
    lightSumTo_eq, clear]

theorem pass_linear (D R q k x y a c : ℕ) (W : Prices) (size : k+x ≤ q)
    (m : ℕ) (v : ℕ → ℕ) (T : ℕ → ℕ → ℕ → ℕ) :
    _root_.Uniform2754.LightCost.sumTo (fun z => v z * pass D R q k x y a c (T z) W) m =
      pass D R q k x y a c (fun n e => _root_.Uniform2754.LightCost.sumTo (fun z => v z * T z n e) m) W := by
  simp only [pass_expand _ _ _ _ _ _ _ _ _ _ size, lightSumTo_eq, sum_mul, mul_sum]
  rw [sum_comm (s := range m)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_comm (s := range m)]
  refine sum_congr rfl fun e _ => sum_congr rfl fun z _ => ?_
  ac_rfl

#print axioms pass_linear
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
