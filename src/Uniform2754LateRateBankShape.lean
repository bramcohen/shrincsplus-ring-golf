import Uniform2754LateBlockFold
/-!
Shape of the Late rate banks (danieljperry-c1, CH38).

The thinning kernel of the Late fold is the registry `rates[m][k][e][l][i]`
(`Uniform2754LateBlockFold.lean`, `Bank`).  No closed form is known for `e + l < 6`, and the prime
factorisations rule one out (the `k = 1, 2, 3` out-flag totals carry the primes 7547, 170411939 and
1108350293), so the six banks enter the sheet as a **named data input** and the files
`Uniform2754LateRateBankB0.lean` .. `B5.lean` carry the `k + e + l ≤ 8` subset of that input.

This file is the part that is not data: the key list of the subset, the per-row shape predicate,
and the bridge from the decidable whole-table check to the proposition the fold consumes.

* `keys` is the 330 keys `(k, e, l, i)` with `k + e + l ≤ 8`.
* `RowShape k e l r` says a listed outcome is well formed: `tag < 3`, `surv ≤ k + e + l`, `0 < wt`.
* `bankShape f` checks every row of every key, by `decide +kernel` in each bank file.
* `shape_of` turns that one Boolean into the per-row statement.

No `sorry`.  No data in this file.
-/
namespace Uniform2754.LateRateBank

open Uniform2754.LateBlockFold

/-- The keys of the carried subset: `k + e + l ≤ 8`, both in-flags. -/
def keys : List (ℕ × ℕ × ℕ × Bool) :=
  (List.range 9).flatMap fun k => (List.range 9).flatMap fun e => (List.range 9).flatMap fun l =>
    if k + e + l ≤ 8 then [(k, e, l, false), (k, e, l, true)] else []

/-- A listed outcome is well formed at its key. -/
def RowShape (k e l : ℕ) (r : Rate) : Bool :=
  decide (r.tag < 3) && decide (r.surv ≤ k + e + l) && decide (0 < r.wt)

/-- The whole-table check, discharged by `decide +kernel` in each bank file. -/
def bankShape (f : ℕ → ℕ → ℕ → Bool → List Rate) : Bool :=
  keys.all fun key => (f key.1 key.2.1 key.2.2.1 key.2.2.2).all (RowShape key.1 key.2.1 key.2.2.1)

theorem mem_keys {k e l : ℕ} (i : Bool) (h : k + e + l ≤ 8) : (k, e, l, i) ∈ keys := by
  simp only [keys, List.mem_flatMap, List.mem_range]
  refine ⟨k, by omega, e, by omega, l, by omega, ?_⟩
  rw [if_pos h]
  cases i <;> simp

/-- The data fact, per row: every outcome the bank lists at a carried key is well formed. -/
theorem shape_of {f : ℕ → ℕ → ℕ → Bool → List Rate} (hs : bankShape f = true) {k e l : ℕ}
    {i : Bool} (h : k + e + l ≤ 8) {r : Rate} (hr : r ∈ f k e l i) :
    r.tag < 3 ∧ r.surv ≤ k + e + l ∧ 0 < r.wt := by
  have h1 := List.all_eq_true.1 hs _ (mem_keys i h)
  have h2 := List.all_eq_true.1 h1 r hr
  simp only [RowShape, Bool.and_eq_true, decide_eq_true_eq] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩

#print axioms shape_of

end Uniform2754.LateRateBank
