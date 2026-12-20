import Uniform2754HighSourceOrderedEventOrdPinDegree

/-! A cover of the weight on a fixed layer by products of color prices.
Each summand may use a different upper polynomial for the forest. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {α β : Type} [DecidableEq α] [DecidableEq β]

theorem project_cover {ι : Type} (D : Finset α) (A : Finset β)
    (s : Finset ι) (cost : Finset α → ℝ)
    (f : ι → PinFlow α) (w : ι → α → PinFlow β) (bound : ι → PinFlow β)
    (hl : ∀ j ∈ s, ∀ i, ofDegree 1 (w j i))
    (hc : ∀ U ∈ D.powersetCard A.card,
      cost U ≤ ∑ j ∈ s, (f j).coeff U * (∏ i ∈ U, w j i).coeff A)
    (hf : ∀ j ∈ s, project D (w j) (f j) ≤ bound j) :
    (∑ U ∈ D.powersetCard A.card, cost U) ≤ ∑ j ∈ s, (bound j).coeff A := by
  refine (sum_le_sum hc).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun j hj => by
    rw [← project_degree D (hl j hj)]
    exact le_def.mp (hf j hj) A

theorem price_le_coeff {w : α → PinFlow β} (hw : ∀ i, 0 ≤ w i)
    (U : Finset α) (c : α → β) (hinj : Set.InjOn c U) :
    (∏ i ∈ U, (w i).coeff {c i}) ≤ (∏ i ∈ U, w i).coeff (U.image c) := by
  induction U using Finset.induction_on with
  | empty => simp [one_coeff]
  | @insert i U hi ih =>
    have hsub : Set.InjOn c U := hinj.mono (by simp)
    have hc : c i ∉ U.image c := by
      rintro h
      obtain ⟨j,hj,e⟩ := mem_image.mp h
      have eq := hinj (show j ∈ insert i U from mem_insert_of_mem hj)
        (show i ∈ insert i U from mem_insert_self _ _) e
      exact hi (eq ▸ hj)
    rw [prod_insert hi,prod_insert hi,image_insert,mul_coeff]
    have ht := prod_nonneg (s := U) (f := w) fun j _ => hw j
    refine (mul_le_mul_of_nonneg_left (ih hsub) (coeff_nonneg (hw i) _)).trans ?_
    have hs : {c i} ∈ (insert (c i) (U.image c)).powerset :=
      mem_powerset.mpr (singleton_subset_iff.mpr (mem_insert_self _ _))
    have e : insert (c i) (U.image c) \ {c i} = U.image c := by
      rw [sdiff_singleton_eq_erase,erase_insert hc]
    apply le_trans _ (single_le_sum (fun B _ =>
      mul_nonneg (coeff_nonneg (hw i) B) (coeff_nonneg ht _)) hs)
    rw [e]

#print axioms project_cover
#print axioms price_le_coeff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
