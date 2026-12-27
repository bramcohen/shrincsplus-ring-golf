import Uniform2752GuardFeeFlat

/-! Statement and proofs; built by the lead before landing.

Adapted from `Alias29ContactsGuardLaw.momentEq` (same argument); changes: the power `(fraction x ·)^d` is replaced by an arbitrary function `φ`
of the fraction, and the weights are the draws of an arbitrary family `w`.
Statement first. `average_draws_eq`: for `w : H → Site → ℚ` and `φ : ℚ → ℚ`,
`Masks.average (draws w) decode (fun g => φ (Masks.pass PhysicalRanks.uniform (realize c) g)) =
  ∑ e : H → Site, (∏ j, w j (e j)) * (guardLaw H).ev (fun col => φ (fraction c (couple (e, col))))`.
`average_fee_eq`: for `φ = Moment.fee θ` the right side is `∑ e, (∏ j, w j (e j)) * guardFeeFn θ c e`, the product fill average of the guard fee.
The hypotheses are jointly satisfiable (for example `H` empty). -/

namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
noncomputable section

variable {H : Type} [Fintype H] [DecidableEq H]

theorem average_draws_eq (c : Site) (w : H → Site → ℚ) (φ : ℚ → ℚ) :
    Masks.average (draws w) decode (fun g => φ (Masks.pass PhysicalRanks.uniform (realize c) g)) =
      ∑ e : H → Site, (∏ j, w j (e j)) *
        (guardLaw H).ev (fun col => φ (PhysicalRanks.fraction c (couple (e, col)))) := by
  rw [Masks.average, ← couple.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [guardMean, avg, Fintype.card_fun, Nat.cast_pow, sum_div, mul_sum]
  apply sum_congr rfl
  intro col _
  change (∏ j, w j (e j) / (Fintype.card Column : ℚ)) *
    φ (PhysicalRanks.fraction c (couple (e, col))) = _
  rw [prod_div_distrib, prod_const, card_univ]
  ring

theorem average_fee_eq (c : Site) (w : H → Site → ℚ) (θ : ℚ) :
    Masks.average (draws w) decode (fun g => Moment.fee θ (Masks.pass PhysicalRanks.uniform (realize c) g)) =
      ∑ e : H → Site, (∏ j, w j (e j)) * guardFeeFn θ c e :=
  average_draws_eq c w (Moment.fee θ)

#print axioms average_draws_eq
#print axioms average_fee_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry
