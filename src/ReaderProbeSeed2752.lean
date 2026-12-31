import ReaderProbeFlow2752

/-! See ProbeSeed2752. -/
namespace Uniform2754.Menu.Transport.Probe
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem CanMove.ofSeed {Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y]
    {a b : Y → ℚ} {S T : Finset Y} (p : Z → ℚ) (L R : Z → Y)
    (pos : ∀ z, 0 ≤ p z)
    (left : ∀ i ∈ S, (∑ z, if L z = i then p z else 0) = a i)
    (right : ∀ j, (∑ z, if R z = j then p z else 0) ≤ b j)
    (keep : ∀ z, 0 < p z → L z ∈ S → R z ∈ T) :
    CanMove a b S T := by
  let F (i j : Y) := ∑ z, if L z = i ∧ R z = j then p z else 0
  refine ⟨F,?_,?_,?_,?_⟩
  · intro i j
    apply sum_nonneg
    intro z _
    split
    · exact pos z
    · exact le_rfl
  · intro i hi
    unfold F
    rw [Finset.sum_comm,← left i hi]
    apply sum_congr rfl
    intro z _
    by_cases h : L z = i <;> simp [h]
  · intro j
    unfold F
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) (right j)
    apply sum_congr rfl
    intro z _
    by_cases h : R z = j <;> simp [h]
  · intro i hi j gt
    by_contra outside
    have zero : F i j = 0 := by
      apply sum_eq_zero
      intro z _
      split
      · rename_i h
        apply le_antisymm _ (pos z)
        apply le_of_not_gt
        intro positive
        exact outside (h.2 ▸ keep z positive (h.1.symm ▸ hi))
      · rfl
    exact gt.ne' zero

#print axioms CanMove.ofSeed
end Uniform2754.Menu.Transport.Probe
