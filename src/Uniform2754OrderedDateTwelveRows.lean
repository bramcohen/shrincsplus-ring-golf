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

* `dateTwelveSum_mono_cap`, `DateTwelveBound.of_cap`: the chain's ledgers (`ChainRepairLedger`, `...FinalCap`) carry a
  table `E` with `table8 a b <= E a b` only for `a + b <= n`; the date-twelve sum only reads `k + h <= 77`, so the
  obligation for `E` gives it for any table below `E` on that range;
* `dateTwelveBound_of_cap_rows`: both together, the row form for a capped table `E`.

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

theorem dateTwelve_factor_nonneg (N k m : ℕ) :
    0 ≤ (N.descFactorial (k + m) : ℚ) / ((k.factorial : ℚ) * 2048 ^ (k + m)) :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))

theorem dateTwelveTerm_mono_cap {t8 E : ℕ → ℕ → ℚ} (N k m : ℕ) (c : t8 k m ≤ E k m) :
    dateTwelveTerm t8 N k m ≤ dateTwelveTerm E N k m := by
  unfold dateTwelveTerm tariffT
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right c (Nat.cast_nonneg _)) (dateTwelve_factor_nonneg N k m)

theorem dateTwelveSum_mono_cap_gen {t8 E : ℕ → ℕ → ℚ} (N : ℕ)
    (cap : ∀ k h, k + h ≤ N → t8 k h ≤ E k h) :
    dateTwelveSum t8 N ≤ dateTwelveSum E N := by
  unfold dateTwelveSum
  refine sum_le_sum fun p hp => ?_
  have hp' := (mem_filter.mp hp).2
  exact dateTwelveTerm_mono_cap N p.1 p.2 (cap p.1 p.2 hp')

theorem dateTwelveSum_mono_cap {t8 E : ℕ → ℕ → ℚ} (cap : ∀ k h, k + h ≤ 77 → t8 k h ≤ E k h) :
    dateTwelveSum t8 77 ≤ dateTwelveSum E 77 :=
  dateTwelveSum_mono_cap_gen 77 cap

theorem DateTwelveBound.of_cap {t8 E : ℕ → ℕ → ℚ} (cap : ∀ k h, k + h ≤ 77 → t8 k h ≤ E k h)
    (hb : DateTwelveBound E) : DateTwelveBound t8 :=
  (dateTwelveSum_mono_cap cap).trans hb

theorem dateTwelveBound_of_cap_rows {t8 E : ℕ → ℕ → ℚ} (cap : ∀ k h, k + h ≤ 77 → t8 k h ≤ E k h)
    (r : ℕ → ℚ) (hr : ∀ k, k ≤ 77 → ∑ h ∈ range (78 - k), dateTwelveTerm E 77 k h ≤ r k)
    (hsum : ∑ k ∈ range 78, r k ≤ 1 / 2 ^ 25) : DateTwelveBound t8 :=
  DateTwelveBound.of_cap cap (dateTwelveBound_of_rows r hr hsum)

#print axioms dateTwelveBound_of_rows
#print axioms dateTwelveSum_mono_cap_gen
#print axioms dateTwelveSum_mono_cap
#print axioms DateTwelveBound.of_cap
#print axioms dateTwelveBound_of_cap_rows

end Uniform2754.OrderedAssign
