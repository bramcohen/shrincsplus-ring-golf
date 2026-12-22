import Uniform2754LightRootFlagRank
import Uniform2754LightRootRank

/-! UNTESTED. The root rank is supported only where `g = 0`, `G = 0` and the flag is not one: `rank_root_off` kills the rows
with `g` or `G` nonzero and `rank_root_flag_one` the rows with `F = 1`. `rank_root_support` packages both, and
`rank_root_nonzero_imp` is its contrapositive for a consumer that only needs the shape of nonzero entries. No `sorry`. -/
namespace WarmCore.Intake.Light

theorem rank_root_support (s : Setup) (l i g F G : Nat) (e : l < 10) (h : g ≠ 0 ∨ G ≠ 0 ∨ F = 1) :
    s.rank 0 (s.state 0) l i g F G = 0 := by
  rcases h with h | h | h
  · exact rank_root_off s l i g F G e (Or.inl h)
  · exact rank_root_off s l i g F G e (Or.inr h)
  · subst h
    exact rank_root_flag_one s l i g G e

theorem rank_root_nonzero_imp (s : Setup) (l i g F G : Nat) (e : l < 10)
    (h : s.rank 0 (s.state 0) l i g F G ≠ 0) : g = 0 ∧ G = 0 ∧ F ≠ 1 := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply rank_root_support s l i g F G e
  by_cases h1 : g = 0
  · by_cases h2 : G = 0
    · right; right
      apply Classical.byContradiction
      intro hf
      exact hn ⟨h1, h2, hf⟩
    · right; left; exact h2
  · left; exact h1

#print axioms rank_root_support
#print axioms rank_root_nonzero_imp
end WarmCore.Intake.Light
