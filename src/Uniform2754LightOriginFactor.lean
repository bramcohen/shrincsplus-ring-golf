import Uniform2754LightOriginCore
import Uniform2754LightOriginSingle
import Uniform2754LightOriginSum

/-! UNTESTED. Only the constant-split matrix at each origin contributes. The common denominator power is now outside the entire binomial sum. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu


open _root_.Uniform2754.LightOriginFold (core dot_price)

theorem origin_price (q k : ℕ) (p : Menu) (K : LaneTable) :
    kernelPrice q p K (Paired.Duty.start (Reuse.origin k)) 0 0 =
      _root_.Uniform2754.LightOriginFold.dot (fun g d => p g (4+16*d)) (K k 0 0) *
        (2^24)^(q-k) := by
  change priceView (kernelPrice q p K) k 0 0 0 0 0 0 = _
  rw [← numericPrices_eq]
  simpa [numericPrices] using dot_price q k p (K k 0)

theorem origin_core (u q : ℕ) (p : Menu) (K : LaneTable)
    (ok : ∀ k ≤ q, kernelTile u 0 p false false K k 0 0 = true) :
    FittedLoad.rootSparseQ u q p = (den u 0)^q *
      core q u (16*radix 0) (fun g d => p g (4+16*d)) (fun k => K k 0 0) := by
  rw [FittedLoad.rootSparseQ, lightSumTo_eq, core, _root_.Uniform2754.LightOriginFold.total,
    (originFold_step q _ _ q).2, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [origin_single u q k le p K (ok k le), origin_price, Nat.add_sub_cancel,
    mul_pow ((u-1)*(16*radix 0)) (2^24), mul_pow (u-1) (16*radix 0)]
  ac_rfl

#print axioms origin_core
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
