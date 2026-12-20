import Uniform2754HighSourceOrderedEventOrdTransferLayer

/-! An opening comparison on the roots before day ten and local
comparisons thereafter suffice for the full forest. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace RequestForest
open ForestJoint ForestMass PinFlow

variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : ForestMass.Field)
  (D : RequestChain RequestRow) (f : ℕ → Slice)
local notation "L" => labels R b P E 46
local notation "G" => forestProduct R P E L

def Opening : Prop :=
  ∀ U ⊆ latePins 10 P,
    (G 10 0).coeff (marksAt P 10 ∪ U) ≤
      ∑ x ∈ (D.states 10).filter (fun x => f 10 = x.marks),
        D.initial x * (requests R b P E 10 x).coeff U

structure Comparisons : Prop where
  first : Opening R b P E D f
  next : ∀ t, 10 ≤ t → t ≤ 44 → ∀ x ∈ D.states t, f t = x.marks → Layer R b P E D f t x
  last : ∀ x ∈ D.states 44, pureWord (f 45) ∈ D.states 45 →
    D.edge 44 x (pureWord (f 45)) *
      (∏ y ∈ f 45, E 44 y * PinFlow.marked b P 45 y) ≤ D.finish x (f 45)

theorem local_of_comparisons (hR : ∀ s, R s = ∅ ∨ ∃ x, R s = {x})
    (he : ∀ s x, 0 ≤ E s x) (hb : ∀ s, 0 ≤ b s)
    (hp : ∀ p ∈ P, 10 ≤ p.1 ∧ p.1 ≤ 45) (hv : ∀ x, D.visible x = x.marks)
    (h : Comparisons R b P E D f) : LocalCover R b P E D f := by
  refine ⟨hv,fun p hm => (hp p hm).2,?_,fun t ht hu x hx hm =>
    step_of_layer R b P E D f hR he hb t hu x (h.next t ht hu x hx hm),h.last⟩
  have hs : marksAt P 10 ∪ latePins 10 P = P := by
    ext p
    simp only [marksAt,latePins,mem_union,mem_filter]
    by_cases hm : p ∈ P
    · have := (hp p hm).1
      simp only [hm,true_and,iff_true]
      omega
    · simp [hm]
  have hg : 0 ≤ G 36 10 := by
    apply PinFlow.le_def.mpr
    intro U
    rw [zero_coeff,forest_coeff R P E L hR]
    exact budget_nonneg he (labels_local hb he).nonneg _ _ _
  have ha : ∀ p ∈ marksAt P 10, Avoids p (G 36 10) :=
    fun _ hm => avoids_forest R b P E _ _ (mem_filter.mp hm).2.le
  have eq : G 46 0 = G 36 10 * G 10 0 := by
    unfold forestProduct
    rw [show 46 = 10+36 by rfl, prod_range_add,mul_comm]
    simp only [Nat.zero_add]
  have hh := append_roots _ _ _ _ _ _ _ hg ha h.first
  rw [hs,← eq,← joint_coeff R P E b hR 46] at hh
  simp only [atCut,pending_eq,mul_ite,mul_zero,← sum_filter]
  exact hh

#print axioms local_of_comparisons
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
