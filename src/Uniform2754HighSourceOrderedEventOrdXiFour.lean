import Uniform2754HighSourceOrderedEventOrdXiInd
/-!
The root-facing factor on a four-site window as a once-only flag (amine).  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names.
Imports OrdXiInd (`Meet`, `xiInd`, `xiW`).

For the window `rho = {c1, c2, c3, c4}` of four chain values (the sites of `A_t`), meeting `S` means some `c_k` is the chain coordinate of a site of `S`:
* `meet_four_iff` : `Meet S {c1,c2,c3,c4} <-> P1 or P2 or P3 or P4`, `Pk := exists x in S, cc x = c_k`,
* `xiW_four`      : `xiW Xi S {c1,c2,c3,c4} = if (not P1 and not P2 and not P3 and not P4) then 1 else Xi`,
which is exactly the flag of `first_occ_four` / `flag_first_occ_sum` / `flag_le_mul` with `p_k = P_k` (occupied site `x_k` in `S'`).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem meet_four_iff (S : Finset Site) (c1 c2 c3 c4 : ZMod 2049) :
    Meet S {c1, c2, c3, c4} ↔
      (∃ x ∈ S, cc x = c1) ∨ (∃ x ∈ S, cc x = c2) ∨ (∃ x ∈ S, cc x = c3) ∨ (∃ x ∈ S, cc x = c4) := by
  unfold Meet
  constructor
  · rintro ⟨x, hx, h⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact Or.inl ⟨x, hx, h⟩
    · exact Or.inr (Or.inl ⟨x, hx, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx, h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨x, hx, h⟩))
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩ | ⟨x, hx, h⟩ | ⟨x, hx, h⟩) <;>
      exact ⟨x, hx, by simp [h]⟩

theorem xiW_four (Xi : ℝ) (S : Finset Site) (c1 c2 c3 c4 : ZMod 2049) :
    xiW Xi S {c1, c2, c3, c4} =
      if (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ ¬ (∃ x ∈ S, cc x = c3) ∧ ¬ (∃ x ∈ S, cc x = c4))
        then 1 else Xi := by
  unfold xiW xiInd
  by_cases h : Meet S {c1, c2, c3, c4}
  · have h' := (meet_four_iff S c1 c2 c3 c4).1 h
    have : ¬ (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ ¬ (∃ x ∈ S, cc x = c3) ∧ ¬ (∃ x ∈ S, cc x = c4)) := by
      rintro ⟨n1, n2, n3, n4⟩
      rcases h' with h1 | h1 | h1 | h1
      exacts [n1 h1, n2 h1, n3 h1, n4 h1]
    rw [if_pos h, if_neg this, pow_one]
  · have h' : ¬ ((∃ x ∈ S, cc x = c1) ∨ (∃ x ∈ S, cc x = c2) ∨ (∃ x ∈ S, cc x = c3) ∨ (∃ x ∈ S, cc x = c4)) :=
      fun hh => h ((meet_four_iff S c1 c2 c3 c4).2 hh)
    have : (¬ (∃ x ∈ S, cc x = c1) ∧ ¬ (∃ x ∈ S, cc x = c2) ∧ ¬ (∃ x ∈ S, cc x = c3) ∧ ¬ (∃ x ∈ S, cc x = c4)) :=
      ⟨fun e => h' (Or.inl e), fun e => h' (Or.inr (Or.inl e)),
        fun e => h' (Or.inr (Or.inr (Or.inl e))), fun e => h' (Or.inr (Or.inr (Or.inr e)))⟩
    rw [if_neg h, if_pos this, pow_zero]

#print axioms meet_four_iff
#print axioms xiW_four
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
