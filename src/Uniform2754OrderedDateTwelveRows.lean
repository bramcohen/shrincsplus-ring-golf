import Uniform2754OrderedDateTwelve
/-!
UNTESTED (not built by the author).

Piece (37): the date-12 obligation checked one row `k` at a time.

`OrderedDateTwelve.dateTwelveBound_of_terms` takes one bound `b k h` per term and a single double sum.  The
accepted builds on main (PRs on `PairBatch`, `Alias29PinSix`, `Alias29PinWeightData`) lower peak memory by
checking each index separately, so here is the row form:

* `dateTwelveBound_of_rows`: if for every `k <= 77` the row sum `sum_{h < 78 - k} dateTwelveTerm t8 77 k h` is
  at most `r k`, and `sum_{k < 78} r k <= 2^-25`, then `DateTwelveBound t8`.

Each row inequality is then a separate evaluation (78 small kernel checks against `Partial.table8` instead of
one double sum), and the outer sum of the 78 rational row bounds is one cheap `norm_num`/`decide` check.

Consumer: `DateTwelveBound t8`, the overflow debit of the ordered branch.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Finset

theorem dateTwelveBound_of_rows {t8 : ℕ → ℕ → ℚ} (r : ℕ → ℚ)
    (hr : ∀ k, k ≤ 77 → ∑ h ∈ range (78 - k), dateTwelveTerm t8 77 k h ≤ r k)
    (hsum : ∑ k ∈ range 78, r k ≤ 1 / 2 ^ 25) : DateTwelveBound t8 := by
  unfold DateTwelveBound
  rw [dateTwelveSum_eq]
  refine le_trans ?_ hsum
  refine sum_le_sum fun k hk => hr k ?_
  have := mem_range.mp hk
  omega

#print axioms dateTwelveBound_of_rows

end Uniform2754.OrderedAssign
