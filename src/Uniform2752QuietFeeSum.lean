import Uniform2752FinalPGuardFee

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): sums of the guard fee over a finite set of helper tuples.
Statement first. `fee_sum_le`: for a finite set `T` of tuples `a : H → X`, a word `v`, a nonnegative fee parameter `θ`, and
bounds `A`, `B` on the sums of the first and second guard moments
`∑ a ∈ T, (guardData (p ∘ a)).m v ≤ A`, `∑ a ∈ T, (guardData (p ∘ a)).second v ≤ B`,
the sum of the guard expectations of the fee satisfies
`∑ a ∈ T, (guardLaw H).ev (fun c => Moment.fee θ ((guardData (p ∘ a)).g v c)) ≤ if θ = 0 then A else B / (4 * θ)`.
It sums `guard_fee_le` over `T`; with `moment_sum_le` it turns a mode's `Bounds` rows into the `hGV2` left-hand side.
The hypotheses are jointly satisfiable (for example `T = ∅`, `A = B = 0`). -/

namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths ChainCompact
open scoped Classical BigOperators NNRat
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

theorem fee_sum_le {X H : Type} [Fintype H] [DecidableEq H] (p : X → Path) (T : Finset (H → X))
    (v : Word44) (θ : ℚ) (hθ : 0 ≤ θ) (A B : ℚ)
    (hA : ∑ a ∈ T, (guardData (p ∘ a)).m v ≤ A)
    (hB : ∑ a ∈ T, (guardData (p ∘ a)).second v ≤ B) :
    ∑ a ∈ T, (guardLaw H).ev (fun c => Moment.fee θ ((guardData (p ∘ a)).g v c)) ≤
      if θ = 0 then A else B / (4 * θ) := by
  have hfee := fun a : H → X => guard_fee_le (guardData (p ∘ a)) v θ hθ
  by_cases h0 : θ = 0
  · rw [if_pos h0]
    refine (sum_le_sum fun a _ => ?_).trans hA
    simpa [h0] using hfee a
  · rw [if_neg h0]
    have hpos : 0 < 4 * θ := by
      have := lt_of_le_of_ne hθ (Ne.symm h0)
      linarith
    calc ∑ a ∈ T, (guardLaw H).ev (fun c => Moment.fee θ ((guardData (p ∘ a)).g v c))
        ≤ ∑ a ∈ T, (guardData (p ∘ a)).second v / (4 * θ) :=
          sum_le_sum fun a _ => by simpa [h0] using hfee a
      _ = (∑ a ∈ T, (guardData (p ∘ a)).second v) / (4 * θ) := by rw [sum_div]
      _ ≤ B / (4 * θ) := div_le_div_of_nonneg_right hB hpos.le

#print axioms fee_sum_le
end
end Uniform2754.ChainDetailed.Product
