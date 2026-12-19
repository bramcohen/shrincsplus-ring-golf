import Uniform2754HighSourceOrderedEventStatesDom
/-!
The inclusion-exclusion value of the covering event (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive.

For states `s : Finset A` (the atoms a helper supplies), `covInd f = 1` iff every atom is supplied by some slot.
* `covInd_expand` : `covInd f = sum_J (-1)^|J| [forall i, Disjoint (f i) J]`.
* `stSum_cover` : for any slot laws `nu`, `stSum nu covInd = sum_J (-1)^|J| prod_i (sum_s [Disjoint s J] nu i s)`.
  With the five-state law of a background helper and the exact companion law this is `guardVec` of the model (`noneC(J)^c noneB(J)^(q - c)`).
* `covInd_bottom` : emptying a slot never helps (the hypothesis of `states_dom`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

section
variable {A : Type} [Fintype A] [DecidableEq A]

/-- Every atom is supplied by some slot. -/
def Covered {q : ℕ} (f : Fin q → Finset A) : Prop := ∀ a, ∃ i, a ∈ f i

def covInd {q : ℕ} (f : Fin q → Finset A) : ℚ := if Covered f then 1 else 0

theorem covInd_bottom {q : ℕ} (f : Fin q → Finset A) (i : Fin q) :
    covInd (Function.update f i ∅) ≤ covInd f := by
  unfold covInd
  by_cases h : Covered (Function.update f i ∅)
  · have : Covered f := by
      intro a
      obtain ⟨j, hj⟩ := h a
      by_cases hji : j = i
      · subst hji; simp at hj
      · refine ⟨j, ?_⟩
        rwa [Function.update_of_ne hji] at hj
    rw [if_pos h, if_pos this]
  · rw [if_neg h]
    split_ifs <;> norm_num

theorem covInd_expand {q : ℕ} (f : Fin q → Finset A) :
    covInd f = ∑ J : Finset A, (-1 : ℚ) ^ J.card * (if ∀ i, Disjoint (f i) J then 1 else 0) := by
  set u : A → ℚ := fun a => if ∀ i, a ∉ f i then 1 else 0 with hu
  have h1 : covInd f = ∏ a : A, (1 - u a) := by
    unfold covInd
    have e : (∏ a : A, (if ∃ i, a ∈ f i then (1 : ℚ) else 0)) = if Covered f then 1 else 0 := by
      rw [Finset.prod_boole]
      simp only [Finset.mem_univ, forall_true_left, Covered]
      by_cases hc : ∀ (i : A), ∃ j, i ∈ f j <;> simp only [hc, if_true, if_false]
    rw [← e]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [hu]
    by_cases h : ∃ i, a ∈ f i
    · have h' : ¬ ∀ i, a ∉ f i := by
        push_neg
        exact h
      simp [h, h']
    · have h' : ∀ i, a ∉ f i := by
        push_neg at h
        exact h
      simp [h, h']
  have h2 : ∏ a : A, (1 - u a) = ∑ J : Finset A, (-1 : ℚ) ^ J.card * ∏ a ∈ J, u a := by
    have := Finset.prod_add (fun a => -(u a)) (fun _ => (1 : ℚ)) (Finset.univ : Finset A)
    simp only [Finset.powerset_univ, Finset.prod_const_one, mul_one] at this
    rw [show ∏ a : A, (1 - u a) = ∏ a : A, (-(u a) + 1) from
      Finset.prod_congr rfl fun a _ => by ring, this]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [show (∏ a ∈ J, -(u a)) = ∏ a ∈ J, ((-1 : ℚ) * u a) from
      Finset.prod_congr rfl fun a _ => by ring, Finset.prod_mul_distrib, Finset.prod_const]
  rw [h1, h2]
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  simp only [hu]
  rw [Finset.prod_boole]
  have : (∀ a ∈ J, ∀ i, a ∉ f i) ↔ ∀ i, Disjoint (f i) J := by
    constructor
    · intro h i
      rw [Finset.disjoint_left]
      intro a ha haJ
      exact h a haJ i ha
    · intro h a haJ i ha
      exact (Finset.disjoint_left.mp (h i)) ha haJ
  simp only [this]

theorem stSum_cover {q : ℕ} (ν : Fin q → Finset A → ℚ) :
    stSum ν covInd = ∑ J : Finset A, (-1 : ℚ) ^ J.card *
      ∏ i, ∑ s : Finset A, (if Disjoint s J then ν i s else 0) := by
  unfold stSum
  simp only [covInd_expand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  have e : ∀ f : Fin q → Finset A, (∏ i, ν i (f i)) * ((-1 : ℚ) ^ J.card *
      (if ∀ i, Disjoint (f i) J then 1 else 0)) =
      (-1 : ℚ) ^ J.card * ∏ i, (if Disjoint (f i) J then ν i (f i) else 0) := by
    intro f
    rw [Finset.prod_ite_zero]
    by_cases h : ∀ i, Disjoint (f i) J
    · simp [h]; ring
    · simp [h]
  simp only [e]
  rw [← Finset.mul_sum]
  congr 1
  exact (Fintype.prod_sum (fun i s => if Disjoint s J then ν i s else 0)).symm

#print axioms covInd_bottom
#print axioms covInd_expand
#print axioms stSum_cover
end
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
