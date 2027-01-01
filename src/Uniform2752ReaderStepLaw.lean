import Uniform2752ReaderStepGroups

/-! Replace a finite group's hit count by the mass of a covering
event under the conditional law of its observed value. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {W V : Type} [DecidableEq V] (s : Finset W) (event : W → Prop)

theorem law_count (obs : W → V) (support : Finset V) (weight : V → ℚ)
    (target : V → Prop) (price : ℚ)
    (into : ∀ w ∈ s, obs w ∈ support)
    (law : ∀ v ∈ support, ((s.filter (fun w => obs w = v)).card : ℚ) ≤ s.card * weight v)
    (cover : ∀ w ∈ s, event w → target (obs w))
    (cost : (∑ v ∈ support, weight v * (if target v then 1 else 0)) ≤ price) :
    ((s.filter event).card : ℚ) ≤ s.card * price := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _))
  rw [← sum_boole, ← sum_fiberwise_of_maps_to into, mul_sum]
  refine sum_le_sum fun v hv => ?_
  by_cases h : target v
  · rw [if_pos h, mul_one]
    refine le_trans ?_ (law v hv)
    rw [← mul_one (((s.filter (fun w => obs w = v)).card : ℚ)), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun w _ => by split <;> norm_num
  · rw [if_neg h, mul_zero, mul_zero]
    apply le_of_eq
    refine sum_eq_zero fun w hw => if_neg fun e => h ?_
    rw [← (mem_filter.mp hw).2]
    exact cover w (mem_filter.mp hw).1 e

end
end Uniform2754.Compiler.Tape.ReaderService.Account
