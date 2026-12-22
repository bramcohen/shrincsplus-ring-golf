import Uniform2754ChainWarmProofTraceLight

/-! UNTESTED. The initial occupancy of a setup is sparse: `Setup.state 0 k x y z a c t` vanishes unless `y = z = c = t = 0`
(no second or third column and no tag) and `k + x > 0`. `state_zero_sparse` is the vanishing direction and
`state_zero_support` its contrapositive. No `sorry`. -/
namespace WarmCore.Intake.Light
namespace Setup

theorem state_zero_sparse (s : Setup) (k x y z a c t : Nat)
    (h : y ≠ 0 ∨ z ≠ 0 ∨ c ≠ 0 ∨ t ≠ 0 ∨ k + x = 0) : s.state 0 k x y z a c t = 0 := by
  have cond : (y != 0 || z != 0 || c != 0 || t != 0 || k + x == 0) = true := by
    rcases h with h | h | h | h | h <;> simp [h]
  show root s.u s.q s.early s.late k x y z a c t = 0
  unfold root WarmCore.Intake.Flow.start
  rw [if_pos cond]

theorem state_zero_support (s : Setup) (k x y z a c t : Nat) (h : s.state 0 k x y z a c t ≠ 0) :
    y = 0 ∧ z = 0 ∧ c = 0 ∧ t = 0 ∧ 0 < k + x := by
  apply Classical.byContradiction
  intro hn
  apply h
  apply state_zero_sparse
  by_cases hy : y = 0
  · by_cases hz : z = 0
    · by_cases hc : c = 0
      · by_cases ht : t = 0
        · right; right; right; right; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inl ht)))
      · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inl hz)
  · exact Or.inl hy

#print axioms state_zero_sparse
#print axioms state_zero_support
end Setup
end WarmCore.Intake.Light
