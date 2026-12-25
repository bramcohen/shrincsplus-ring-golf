import Uniform2752Total1DWitness

/-! Statement and proofs; built by the lead before landing.

The tighter bound on the first lower tree that the total-ball checker gives: `err4_tight : errF (1 / 2 ^ 126) (tr 4) ≤ 23 / 2 ^ 36`. It is the `errF_le` step of `err4'` (`Uniform2752Total1DWitness`, landed, untouched) without the final step to `shortage 4`: the node `node4_0'` (`1 / 2 ^ 35`) replaces `node4_0` (`1 / 2 ^ 32`), so the weights are `2 ^ 165, 2 ^ 164, 2 ^ 164, 2 ^ 164` at scale `2 ^ 200` and the total `23 * 2 ^ 164`, i.e. `8 * 2^-35 + 7 * 2^-36 = 23 / 2^36`.

**Who is meant to consume it.** `shortage 4` is defined in `src/Alias29SearchRates.lean:100` as `8 / 2 ^ 32 + 7 / 2 ^ 36` (this is the `39 / 2 ^ 36` of the page: `8 / 2 ^ 32 = 32 / 2 ^ 36`). Its Lean consumers on main are `rare i := shortage i + 1 / 2 ^ 86` (`Alias29SearchRates.lean:103`) and `quant i` (`Alias29Scan.lean:89`), besides `err4` itself (`Alias29Shortage.lean:207`). The allowance at layer 0 of the 2,752 candidate is the literal `39 / 2 ^ 36 + 1 / 2 ^ 80` in `Uniform2752Bridge.loss 0` (`Uniform2752Bridge.lean:42`, repeated in `Uniform2752TopTree.loss_zero`); it is a literal there, not a use of `shortage`. So nothing on main uses `23 / 2 ^ 36` yet: a consumer would have to restate `loss 0` (or `shortage 4`) with the smaller number in a new module, which this module does not do. The gain is `16 / 2 ^ 36` of allowance.

**Joint satisfiability.** The statement is a consequence of `node4_0'`, `node4_1`, `node4_2`, `node4_3` (all landed) through `errF_le` with the numerals above (`23 * 2 ^ 164 / 2 ^ 200 = 23 / 2 ^ 36 ≤ 23 / 2 ^ 36`). -/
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

#print axioms err4_tight

end Alias29.Shortage
