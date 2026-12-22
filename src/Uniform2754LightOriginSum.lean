import Uniform2754LightOriginFold
import Uniform2754LightMarkedRoot

/-! UNTESTED. Horner evaluation works even when the width is one. The induction tracks the binomial coefficient and the weighted partial sum together. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu




theorem originFold_step (q u : ℕ) (f : ℕ → ℕ) (m : ℕ) :
    (_root_.Uniform2754.LightOriginFold.step q u f m).1 = q.choose m ∧
    (_root_.Uniform2754.LightOriginFold.step q u f m).2 = ∑ k ∈ range (m+1), q.choose k * ((u-1)^(m-k) * f k) := by
  induction m with
  | zero => simp [_root_.Uniform2754.LightOriginFold.step]
  | succ m ih =>
    have next : (_root_.Uniform2754.LightOriginFold.step q u f m).1 * (q-m) / (m+1) = q.choose (m+1) := by
      rw [ih.1, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel]
      omega
    refine ⟨next, ?_⟩
    simp only [_root_.Uniform2754.LightOriginFold.step, next, ih.2]
    rw [sum_range_succ _ (m+1), Nat.sub_self, pow_zero, one_mul, sum_mul]
    apply congrArg (fun z => z + q.choose (m+1) * f (m+1))
    refine sum_congr rfl fun k hk => ?_
    have le := mem_range.mp hk
    rw [show m+1-k = m-k+1 by omega, pow_succ]
    ac_rfl

theorem rootSparseQ_fold (u q : ℕ) (p : Menu) :
    FittedLoad.rootSparseQ u q p =
      _root_.Uniform2754.LightOriginFold.total q u (fun k => sparsePass u 0 q p false false (Paired.Duty.start (Reuse.origin k))) := by
  rw [FittedLoad.rootSparseQ, lightSumTo_eq, _root_.Uniform2754.LightOriginFold.total, (originFold_step q u _ q).2]

#print axioms rootSparseQ_fold
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
