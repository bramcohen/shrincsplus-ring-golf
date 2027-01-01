import Uniform2752ReaderStepFees

/-! The missing side can change with the suffix index. Regroup at
each index and compare only rates and counts within that group.
Groups with no charged test can use rate zero. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset Outer.Joint.ExtMeterB.Seed
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {W : Type} [Fintype W] {n : ℕ}
    (live : W → Prop) (b : W → Fin n → Bid) (hit : W → ℕ → Prop)
    (part : Bid → Prop) (rate : Bid → ℚ)

def occurs (i : Fin n) (w : W) : Prop := live w ∧ hit w i.val ∧ part (b w i)

omit [Fintype W] in
private theorem hits (i : Fin n) (s : Finset W) :
    (∑ w ∈ s, if live w then ind (hit w i.val ∧ part (b w i)) else 0) =
      ((s.filter (occurs live b hit part i)).card : ℚ) := by
  rw [← sum_boole]
  refine sum_congr rfl fun w _ => ?_
  by_cases h : live w <;> simp [occurs, h, ind]

theorem grouped_steps {T : Fin n → Type} [∀ i, Fintype (T i)]
    (group : ∀ i, W → T i) (price : ∀ i, T i → ℚ)
    (funds : ∀ i w, price i (group i w) ≤ if live w then rate (b w i) else 0)
    (counts : ∀ i t, let s := univ.filter (fun w => group i w = t)
      ((s.filter (occurs live b hit part i)).card : ℚ) ≤ s.card * price i t) :
    StepBound live b hit part rate := by
  intro i
  rw [← sum_fiberwise (s := univ) (g := group i),
      ← sum_fiberwise (s := univ) (g := group i)
        (f := fun w => if live w then rate (b w i) else 0)]
  refine sum_le_sum fun t _ => ?_
  rw [hits]
  refine (counts i t).trans ?_
  have paid := sum_le_sum (s := univ.filter (fun w => group i w = t))
    (f := fun _ => price i t) (g := fun w => if live w then rate (b w i) else 0)
    (fun w hw => by rw [← (mem_filter.mp hw).2]; exact funds i w)
  simpa only [sum_const, nsmul_eq_mul] using paid

end
end Uniform2754.Compiler.Tape.ReaderService.Account
