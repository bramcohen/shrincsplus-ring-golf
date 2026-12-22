import Uniform2754LightSparseEnough

/-! UNTESTED. The initial occupancy `Flow.start` is supported only on `g = c = G = C = 0` and `k + i > 0` (its first `if`
returns `0` otherwise). `start_zero_of` states this, `foldAge_start_zero` shows the folded age sum of the initial occupancy
vanishes when `g != 0`, `G != 0` or `k + i = 0` (every summand has a zero factor `start .. = 0`, since the sum only ranges
over `c, C` and `g, G` are fixed), and `aged_start_zero` is the same for `Flow.aged` (the `memo` wrapper is the identity).
These are the zero regions for the first rank row used by the sparse guards. No `sorry`. -/
namespace WarmCore.Intake.Flow
open Token

theorem start_zero_of (r : Nat → Nat → Nat → Nat) (u q early late k i g c F G C : Nat)
    (h : g ≠ 0 ∨ c ≠ 0 ∨ G ≠ 0 ∨ C ≠ 0 ∨ k + i = 0) :
    start r u q early late k i g c F G C = 0 := by
  unfold start
  rcases h with h | h | h | h | h <;> simp [h]

theorem foldAge_start_zero (r : Nat → Nat → Nat → Nat) (u q early late a b R k i g F G : Nat)
    (h : g ≠ 0 ∨ G ≠ 0 ∨ k + i = 0) :
    WarmCore.Intake.foldAge (start r u q early late) q a b R k i g F G = 0 := by
  unfold WarmCore.Intake.foldAge
  apply accumulate_eq_zero_of
  intro c
  apply accumulate_eq_zero_of
  intro C
  have hz : start r u q early late k i g c F G C = 0 := by
    apply start_zero_of
    rcases h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  rw [hz, Nat.zero_mul]

theorem aged_start_zero (r : Nat → Nat → Nat → Nat) (u q early late a b k i g F G : Nat)
    (h : g ≠ 0 ∨ G ≠ 0 ∨ k + i = 0) :
    aged (start r u q early late) q a b k i g F G = 0 := by
  simp only [aged, memo_eq]
  exact foldAge_start_zero r u q early late a b large k i g F G h

#print axioms start_zero_of
#print axioms foldAge_start_zero
#print axioms aged_start_zero
end WarmCore.Intake.Flow
