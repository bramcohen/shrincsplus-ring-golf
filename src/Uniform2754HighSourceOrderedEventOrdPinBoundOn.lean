import Uniform2754HighSourceOrderedEventOrdPinBundles

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {α ι : Type} [DecidableEq α] {A : Finset α} {v : α → ℝ}
  {f g f' g' : PinFlow α}

/-- Only coefficients supported in A contribute to its convolution. -/
def BoundOn (A : Finset α) (v : α → ℝ) (f g : PinFlow α) : Prop :=
  0 ≤ f ∧ ∀ U ⊆ A, f.coeff U ≤ (∏ p ∈ U, v p) * g.coeff U

theorem BoundOn.mul (h : BoundOn A v f g) (k : BoundOn A v f' g') :
    BoundOn A v (f*f') (g*g') := by
  refine ⟨mul_nonneg h.1 k.1,?_⟩
  intro U hu
  rw [mul_coeff,mul_coeff,mul_sum]
  apply sum_le_sum
  intro T ht
  have hs := mem_powerset.mp ht
  have hl := h.2 T (hs.trans hu)
  have hr := k.2 (U \ T) (sdiff_subset.trans hu)
  refine (mul_le_mul hl hr (coeff_nonneg k.1 _) ((coeff_nonneg h.1 _).trans hl)).trans_eq ?_
  rw [mul_mul_mul_comm,mul_comm (∏ p ∈ T, v p),prod_sdiff hs]

theorem BoundOn.cluster (h : BoundOn A v f g) :
    BoundOn A v (PinFlow.cluster f) (PinFlow.cluster g) := by
  constructor
  · apply le_def.mpr
    intro U
    simp only [zero_coeff,PinFlow.cluster]
    split
    · exact le_rfl
    · exact coeff_nonneg h.1 _
  intro U hu
  simp only [PinFlow.cluster]
  split
  · simp
  · exact h.2 U hu

theorem bound_prod (S : Finset ι) (F G : ι → PinFlow α)
    (h : ∀ i ∈ S, BoundOn A v (F i) (G i)) :
    BoundOn A v (∏ i ∈ S, F i) (∏ i ∈ S, G i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty,prod_empty]
    refine ⟨zero_le_one,fun U _ => ?_⟩
    by_cases hu : U = ∅ <;> simp [one_coeff,hu]
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

#print axioms bound_prod
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
