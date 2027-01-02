import Uniform2752Total1DWitnessCapacity
import Uniform2752Total1DWitnessCoefficient
import Alias29Shortage

/-! Statement and proofs; built by the lead before landing.

Stage 3 of `docs/reduction/Layer0TotalCount.md`: the witness of the node checker, in its own module so that its cost is measured apart from stages 1 and 2. `Alias29Shortage` is not edited.

* `witness : check1DK 7 422 1095 20994 3432 35 24000 = true` by `decide +kernel`, FIRST in the file. The coefficient check of `Uniform2752Total1DWitnessCoefficient` does the seven squarings as single `Nat` multiplications (`W = 24000`); the lead measured 32 s and 13.2 GiB resident (5.4 GiB of it imports) for this statement, `W = 28000` also passes.
* `node4_0' : jt (1 / 2 ^ 126) 7 422 1096 ≤ 1 / 2 ^ 35`, built from `check1DK_sound` as `node4_0` is built from `check_sound` (`1095 + 1 = 1096` by `Nat` literal reduction).
* `err4' : errF (1 / 2 ^ 126) (tr 4) ≤ (shortage 4 : ℝ)`: the proof of `err4` with `node4_0'` and the weight `2 ^ 165 = 46768052394588893382517914646921056628989841375232` for the first node and the total `23 * 2 ^ 164 = 537832602537772273898956018439592151233383175815168` (scale `2 ^ 200`; `8 * 2^-35 + 7 * 2^-36 = 23 / 2^36 ≤ 39 / 2^36`), as in section 5 of the page.

**Joint satisfiability.** The page records `check1D 7 422 1095 20994 3432 35 = true` (and `false` at `e = 36`); the lead measured the packed checker with `W = 24000` (and `28000`) to return `true` at the same input; `node4_0'` and `err4'` are consequences of it with the numerals of the page. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000000

namespace Alias29.Shortage
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Caps
open Alias29.SearchCost

open ShrincsGolfCandidate.Match.Num in
theorem witness : ShrincsGolfCandidate.Match.Num.check1DK 7 422 1095 20994 3432 35 24000 = true := by
  calc
    check1DK 7 422 1095 20994 3432 35 24000 =
        (witness422Capacity && witness422Coefficient && Nat.ble 1 20994 &&
          Nat.ble 1 3432 && Nat.ble 3432 D) := by
      delta check1DK witness422Capacity witness422Coefficient
      with_reducible rfl
    _ = true := by
      rw [witness422Capacity_ok, witness422Coefficient_ok]
      decide +kernel

theorem node4_0' : jt (1 / 2 ^ 126) 7 422 1096 ≤ 1 / 2 ^ 35 :=
  jt_small 7 422 1096 35 (by decide) (by decide) (ShrincsGolfCandidate.Match.Num.check1DK_sound 7 422 1095 20994 3432 35 24000 witness)

theorem err4' : errF (1 / 2 ^ 126) (tr 4) ≤ (shortage 4 : ℝ) := by
  refine (errF_le (1 / 2 ^ 126) [(7, 422, 1096, 46768052394588893382517914646921056628989841375232), (9, 1096, 1965, 23384026197294446691258957323460528314494920687616), (9, 1965, 6839, 23384026197294446691258957323460528314494920687616), (6, 6839, 722181, 23384026197294446691258957323460528314494920687616)] (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨node4_0'.trans (by norm_num), node4_1.trans (by norm_num), node4_2.trans (by norm_num), node4_3.trans (by norm_num)⟩) _ 537832602537772273898956018439592151233383175815168 (by decide +kernel)).trans ?_
  norm_num [shortage,Alt131.ER]

#print axioms witness
#print axioms node4_0'
#print axioms err4'

end Alias29.Shortage
