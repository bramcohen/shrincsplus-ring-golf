import Uniform2754LightPriceDigits
import Uniform2754LightKernelValid
import Uniform2754LightWeightYTile

/-! UNTESTED. Projection has already clipped the second count and reset its absent label. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open _root_.Uniform2754.LightPriceDigits

theorem price_eq_kernel (q k x n y : ℕ) (p : Menu) (K : LaneTable) (a c e : ℕ)
    (hy : y ≤ q-k-x-n) (hc : c < tagRangeSize y) :
    _root_.Uniform2754.LightPriceDigits.price q k x n y p (K k n) a c e = kernelPrice q p K ⟨k,x,y,0,a,c,0⟩ n e := by
  have label : (if y = 0 then 0 else c) = c := by
    unfold tagRangeSize at hc
    by_cases h : y = 0
    · rw [if_pos h] at hc ⊢
      omega
    · exact if_neg h
  simp only [_root_.Uniform2754.LightPriceDigits.price, kernelPrice, min_eq_left hy, label, lightSumTo_eq, S]
  rw [sum_mul]
  refine sum_congr rfl fun g _ => ?_
  exact Nat.mul_assoc _ _ _

theorem KernelValid.of_prices {u b q : ℕ} {p : Menu} {i j : Bool} {K : LaneTable}
    (ok : KernelValid u b q p i j K) (W : WeightTable)
    (prices : ∀ k ≤ q, ∀ x ≤ q-k, ∀ n ≤ q-k-x, ∀ y ≤ q-k-x-n,
      _root_.Uniform2754.LightPriceDigits.check q k x n y p (K k n)
        (fun a c e => W ⟨k,x,y,0,a,c,0⟩ n e) = true) :
    WeightValid u b q p i j W := by
  apply WeightValid.of_y
  intro k hk x hx n hn y hy
  have bound : y ≤ q-k-x-n := by omega
  have test := prices k hk x hx n hn y bound
  simp only [_root_.Uniform2754.LightPriceDigits.check, weightYTile, tagRangeSize,
    List.all_eq_true, List.mem_range, beq_iff_eq] at test ⊢
  intro a ha c hc e he
  exact (test a ha c hc e he).trans ((price_eq_kernel q k x n y p K a c e bound hc).trans
    (ok.read ⟨k,x,y,0,a,c,0⟩ n e hk (show n ≤ q-k by omega) (by omega)))

#print axioms KernelValid.of_prices
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
