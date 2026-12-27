import Uniform2754ChainWarmProofTraceLight

/-! Statement and proofs; built by the lead before landing. Core Lean only.

WalkGuard, §3 of the note Uniform2754WorkerThreeWalkGuard: direct substitution gives
`1 ≤ a ≤ 2016` and `b ≤ 2a` for the age pair `(a,b) = Setup.age u n` at the three widths
`u ∈ {16, 32, 64}` and every step `n` (`age_bounds`); the largest value is `a = 32·64-32 = 2016`
at `n = 3`. -/
namespace WarmCore.Intake.Light

theorem age_bounds (u n : Nat) (hu : u = 16 ∨ u = 32 ∨ u = 64) :
    1 ≤ (Setup.age u n).1 ∧ (Setup.age u n).1 ≤ 2016 ∧
      (Setup.age u n).2 ≤ 2 * (Setup.age u n).1 := by
  unfold Setup.age
  rcases hu with rfl | rfl | rfl <;> split_ifs <;> (try dsimp only) <;> omega

#print axioms age_bounds
end WarmCore.Intake.Light
