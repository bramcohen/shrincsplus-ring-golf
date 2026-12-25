import Uniform2752Total1DWitness
import Uniform2752Bridge

/-! Statement and proofs; built by the lead before landing.

The tighter bound on the first lower tree that the total-ball checker gives: `err4_tight : errF (1 / 2 ^ 126) (tr 4) ≤ 23 / 2 ^ 36`. It is the `errF_le` step of `err4'` (`Uniform2752Total1DWitness`, landed, untouched) without the final step to `shortage 4`: the node `node4_0'` (`1 / 2 ^ 35`) replaces `node4_0` (`1 / 2 ^ 32`), so the weights are `2 ^ 165, 2 ^ 164, 2 ^ 164, 2 ^ 164` at scale `2 ^ 200` and the total `23 * 2 ^ 164`, i.e. `8 * 2^-35 + 7 * 2^-36 = 23 / 2^36`.

**Who is meant to consume it, and the fit.** `shortage 4` is defined in `src/Alias29SearchRates.lean:100` as `8 / 2 ^ 32 + 7 / 2 ^ 36`, which is `135 / 2 ^ 36` (`8 / 2 ^ 32 = 128 / 2 ^ 36`): exactly the old `err4` total `135 * 2 ^ 164` at scale `2 ^ 200`. It is NOT the `39 / 2 ^ 36` of the page. The `39 / 2 ^ 36` is the candidate's own literal: `Uniform2752.Bridge.loss 0 = 39 / 2 ^ 36 + 1 / 2 ^ 80` (`Uniform2752Bridge.lean:42`, repeated in `Uniform2752TopTree.loss_zero`), the layer-0 allowance; it is a literal, not a use of `shortage`. So the old bound `135 / 2 ^ 36` does NOT fit that allowance, and `err4_tight` (`23 / 2 ^ 36`) does, with `16 / 2 ^ 36` to spare. `err4_fits` states the fit in Lean, in the shape `errF + 1 / 2 ^ 80 ≤ loss 0` (the allowance is a sum of the shortage part and the `1 / 2 ^ 80` reserve); `err4_fits_loss` is the weaker `errF ≤ loss 0`. The other Lean consumers of `shortage` on main are `rare` (`Alias29SearchRates.lean:103`) and `quant` (`Alias29Scan.lean:89`); they use `shortage 4`, not this bound.

**Joint satisfiability.** `err4_tight` is a consequence of `node4_0'`, `node4_1`, `node4_2`, `node4_3` (all landed) through `errF_le` with the numerals above (`23 * 2 ^ 164 / 2 ^ 200 = 23 / 2 ^ 36 ≤ 23 / 2 ^ 36`). -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Caps
open Alias29.SearchCost

theorem err4_tight : errF (1 / 2 ^ 126) (tr 4) ≤ (23 : ℝ) / 2 ^ 36 := by
  refine (errF_le (1 / 2 ^ 126) [(7, 422, 1096, 46768052394588893382517914646921056628989841375232), (9, 1096, 1965, 23384026197294446691258957323460528314494920687616), (9, 1965, 6839, 23384026197294446691258957323460528314494920687616), (6, 6839, 722181, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node4_0'.trans (by norm_num), node4_1.trans (by norm_num), node4_2.trans (by norm_num), node4_3.trans (by norm_num)⟩) _ 537832602537772273898956018439592151233383175815168 (by decide +kernel)).trans ?_
  norm_num

/-- The bound fits the layer-0 allowance of the candidate, with `16 / 2 ^ 36` to spare. -/
theorem err4_fits : errF (1 / 2 ^ 126) (tr 4) + 1 / 2 ^ 80 ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) := by
  have h : (Uniform2752.Bridge.loss 0 : ℚ) = 39 / 2 ^ 36 + 1 / 2 ^ 80 := rfl
  have h1 := err4_tight
  have h2 : (23 : ℝ) / 2 ^ 36 ≤ 39 / 2 ^ 36 := by norm_num
  rw [h]
  push_cast
  linarith

theorem err4_fits_loss : errF (1 / 2 ^ 126) (tr 4) ≤ ((Uniform2752.Bridge.loss 0 : ℚ) : ℝ) := by
  have h1 := err4_fits
  have h2 : (0 : ℝ) ≤ 1 / 2 ^ 80 := by positivity
  linarith

#print axioms err4_tight
#print axioms err4_fits
#print axioms err4_fits_loss

end Alias29.Shortage
