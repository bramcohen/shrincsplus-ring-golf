import Uniform2754ChainWarmProofTraceLight

/-! Statement and proofs; built by the lead before landing.

WalkGuard, the quantity that is propagated (note Uniform2754WorkerThreeWalkGuard §2). For a setup `s`
the mass of step `j` is `M_j = ∑_{k=0}^q (gross (eligible (state j)) q k + old j k)`
(`mass`). `mass_induction` is the closing of §4.2: from the seed bound
`16 M_0 ≤ 15 D + 16·2^80` (§2.1) and the step bound `M_{j+1} ≤ M_j + 2^80` (§4.2) it gives
`16 M_j ≤ 15 D + 16 (j+1) 2^80` for `0 ≤ j ≤ 6` (claim (3)), and `mass_lt` gives `M_j < D = 2^192`. -/
namespace WarmCore.Intake.Light
open Token
set_option exponentiation.threshold 65536

/-- The mass of step `j`: live entries plus old entries, over all first coordinates. -/
def mass (s : Setup) (j : Nat) : Nat :=
  accumulate (fun k => gross (eligible (s.state j)) s.q k + s.old j k) (s.q+1)

theorem mass_induction (s : Setup)
    (seed : 16 * mass s 0 ≤ 15 * 2^192 + 16 * 2^80)
    (step : ∀ j, j < 6 → mass s (j+1) ≤ mass s j + 2^80) :
    ∀ j, j ≤ 6 → 16 * mass s j ≤ 15 * 2^192 + 16 * (j+1) * 2^80 := by
  intro j
  induction j with
  | zero =>
    intro _
    generalize (2:Nat)^80 = E at *
    generalize (2:Nat)^192 = D at *
    omega
  | succ n ih =>
    intro h
    have a := ih (by omega)
    have b := step n (by omega)
    generalize (2:Nat)^80 = E at *
    generalize (2:Nat)^192 = D at *
    have e : 16 * (n+1+1) * E = 16 * (n+1) * E + 16 * E := by
      rw [show 16 * (n+1+1) = 16 * (n+1) + 16 by omega, Nat.add_mul]
    omega

theorem mass_lt (s : Setup)
    (seed : 16 * mass s 0 ≤ 15 * 2^192 + 16 * 2^80)
    (step : ∀ j, j < 6 → mass s (j+1) ≤ mass s j + 2^80) :
    ∀ j, j ≤ 6 → mass s j < 2^192 := by
  intro j hj
  have h := mass_induction s seed step j hj
  have c : 16 * (j+1) * 2^80 ≤ 16 * 7 * 2^80 := by
    apply Nat.mul_le_mul_right
    omega
  have d : 16 * 7 * 2^80 < 2^192 := by decide
  generalize (2:Nat)^80 = E at *
  generalize (2:Nat)^192 = D at *
  omega

#print axioms mass_induction
#print axioms mass_lt
end WarmCore.Intake.Light
