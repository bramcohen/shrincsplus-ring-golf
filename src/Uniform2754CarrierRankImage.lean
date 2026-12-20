import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.BigOperators

/-! A set of physical rank keys embeds in the incoming runs. It is
enough to exhibit a run for each key carrying its word and fee. -/
namespace Uniform2754.CarrierRankImage
open Finset

theorem subsum {α β γ : Type*} (S : Finset α) (T : Finset β)
    (u : α → γ) (v : β → γ) (f : α → ℚ) (g : β → ℚ)
    (inj : Set.InjOn u ↑S) (nn : ∀ b ∈ T, 0 ≤ g b)
    (hit : ∀ a ∈ S, ∃ b ∈ T, u a = v b ∧ f a ≤ g b) :
    ∑ a ∈ S, f a ≤ ∑ b ∈ T, g b := by
  classical
  have h (a : S) := hit a.val a.property
  let map := fun a : S => (h a).choose
  have spec (a : S) : map a ∈ T ∧ u a.val = v (map a) ∧ f a.val ≤ g (map a) :=
    (h a).choose_spec
  have hm : Function.Injective map := fun a b eq => Subtype.ext (inj a.property b.property
    ((spec a).2.1.trans ((congrArg v eq).trans (spec b).2.1.symm)))
  rw [← S.sum_attach f]
  refine (sum_le_sum (g := fun a => g (map a)) (fun a _ => (spec a).2.2)).trans ?_
  rw [← sum_image hm.injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun b hb _ => nn b hb)
  intro b hb
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  exact (spec a).1

theorem sum_average {α β : Type*} [Fintype β] (T : Finset α) (f : α → β → ℚ)
    (w : α → ℚ) :
    (∑ a ∈ T, ((∑ b, f a b) / Fintype.card β) * w a) =
      (∑ b, ∑ a ∈ T, w a * f a b) / Fintype.card β := by
  rw [sum_comm (s := univ),sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum, mul_comm, mul_div_assoc]

#print axioms subsum
#print axioms sum_average
end Uniform2754.CarrierRankImage
