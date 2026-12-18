import Uniform2754LateRateBankB0
import Uniform2754LateRateBankB1
import Uniform2754LateRateBankB2
import Uniform2754LateRateBankB3
import Uniform2754LateRateBankB4
import Uniform2754LateRateBankB5
/-!
The Late rate banks as one `Bank` (danieljperry-c1, CH38).

`rateBank` wires the six carried tables into the `Bank` parameter of `Uniform2754LateBlockFold`,
so an instantiation of the Late fold supplies `rateBank` and nothing else for the thinning kernel.
It is a **named data input** (the `k + e + l ≤ 8` subset of
`Uniform2753Rates28b{0..5}.xz`, provenance /private/tmp/primaryStates, 19691 outcomes in 910 KB of
Lean), in the same class as the unportable sweep data; should a generator for the registry turn up,
`rateBank` is the only definition that changes and `rateBank_shape` is the only claim to reprove.

`rateBank_shape` is the per-row shape fact for all six banks at every carried key, assembled from
the six `decide +kernel` checks.  Off the subset (`k + e + l > 8`) and off the six indices the bank
is empty, which is what `rateBank_empty` records; an instantiation that needs a key outside the
subset therefore gets `thin = 0` there and must cut its windows accordingly.

No `sorry`.
-/
namespace Uniform2754.LateRateBank

open Uniform2754.LateBlockFold

/-- The six carried banks as the `Bank` parameter of the Late fold. -/
def rateBank : Bank := fun m =>
  if m = 0 then bankB0
  else if m = 1 then bankB1
  else if m = 2 then bankB2
  else if m = 3 then bankB3
  else if m = 4 then bankB4
  else if m = 5 then bankB5
  else fun _ _ _ _ => []

theorem rateBank_shape {m k e l : ℕ} {i : Bool} (h : k + e + l ≤ 8) {r : Rate}
    (hr : r ∈ rateBank m k e l i) : r.tag < 3 ∧ r.surv ≤ k + e + l ∧ 0 < r.wt := by
  unfold rateBank at hr
  split at hr
  · exact shape_of bankB0_shape h hr
  split at hr
  · exact shape_of bankB1_shape h hr
  split at hr
  · exact shape_of bankB2_shape h hr
  split at hr
  · exact shape_of bankB3_shape h hr
  split at hr
  · exact shape_of bankB4_shape h hr
  split at hr
  · exact shape_of bankB5_shape h hr
  · simp at hr

theorem rateBank_empty {m k e l : ℕ} (i : Bool) (h : 5 < m) : rateBank m k e l i = [] := by
  unfold rateBank
  repeat rw [if_neg (by omega)]

#print axioms rateBank_shape
#print axioms rateBank_empty

end Uniform2754.LateRateBank
