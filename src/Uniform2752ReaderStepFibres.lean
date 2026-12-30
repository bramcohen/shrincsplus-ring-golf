import Uniform2752ReaderStepGroups

/-! For each suffix step and observed history, reindex the corresponding
group by a finite sample space. It suffices that every charged sample
belongs to a set of bounded size. No independence across steps is needed. -/
namespace Uniform2754.Compiler.Tape.ReaderService.Account
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem fibre_count {W V : Type} [Fintype V] (s : Finset W)
    (event : W → Prop) (read : V ≃ ↥s) (good : Finset V) (price : ℚ)
    (cover : ∀ v, event (read v).val → v ∈ good)
    (size : (good.card : ℚ) ≤ Fintype.card V * price) :
    ((s.filter event).card : ℚ) ≤ s.card * price := by
  have hcard : Fintype.card V = s.card :=
    (Fintype.card_congr read).trans (Fintype.card_coe s)
  rw [← hcard, ← sum_boole, ← sum_coe_sort s (fun w => if event w then (1 : ℚ) else 0)]
  refine le_trans ?_ size
  rw [← Equiv.sum_comp read]
  have h : (∑ v : V, if v ∈ good then (1 : ℚ) else 0) = good.card := by
    rw [sum_boole]
    simp
  rw [← h]
  refine sum_le_sum fun v _ => ?_
  by_cases he : event (read v).val
  · simp [he, cover v he]
  · simp [he]
    split <;> norm_num

variable {W : Type} [Fintype W] {n : ℕ}
    (live : W → Prop) (b : W → Fin n → Bid) (hit : W → ℕ → Prop)
    (part : Bid → Prop) (rate : Bid → ℚ)

theorem fibre_steps {T : Fin n → Type} [∀ i, Fintype (T i)]
    (group : ∀ i, W → T i) (price : ∀ i, T i → ℚ)
    (funds : ∀ i w, price i (group i w) ≤ if live w then rate (b w i) else 0)
    {V : ∀ i, T i → Type} [∀ i t, Fintype (V i t)]
    (read : ∀ i t, V i t ≃ ↥(univ.filter (fun w => group i w = t)))
    (good : ∀ i t, Finset (V i t))
    (cover : ∀ i t v, occurs live b hit part i (read i t v).val → v ∈ good i t)
    (size : ∀ i t, ((good i t).card : ℚ) ≤ Fintype.card (V i t) * price i t) :
    StepBound live b hit part rate :=
  grouped_steps live b hit part rate group price funds fun i t =>
    fibre_count _ _ (read i t) (good i t) _ (cover i t) (size i t)

end
end Uniform2754.Compiler.Tape.ReaderService.Account
