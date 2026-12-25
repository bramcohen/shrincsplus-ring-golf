import Uniform2754PairedLowCache
set_option autoImplicit false

/- What a column table of a `PairedLowRun` family stores. `test B C lo n` passes exactly when, for every
`x` in `[lo, lo+n)`, every `y z < 9` with `C x y z ≠ 0`, every `k < 6` and `f < 3`, a nonzero digit
`digit (C x y z) f k` equals `B false f k x y z + 1`: a table entry is a stored value (plus one, zero means
unused) of the rate function `B` it is checked against. This statement has no numeral and no table. -/
namespace Alias29.PairLite.Tape.P1
open FastRows

theorem test_entries {B : Rates} {C : Columns} {lo n : Nat} (h : test B C lo n = true)
    {x y z f k : Nat} (hx : lo ≤ x) (hxn : x < lo + n) (hy : y < 9) (hz : z < 9)
    (hC : C x y z ≠ 0) (hf : f < 3) (hk : k < 6) (hd : digit (C x y z) f k ≠ 0) :
    B false f k x y z + 1 = digit (C x y z) f k := by
  unfold test at h
  rw [List.all_eq_true] at h
  have h1 := h (x - lo) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 y (List.mem_range.mpr hy)
  rw [List.all_eq_true] at h2
  have h3 := h2 z (List.mem_range.mpr hz)
  have e : lo + (x - lo) = x := by omega
  simp only [e, if_neg hC, List.all_eq_true, List.mem_range] at h3
  have h4 := h3 k hk f hf
  simp only [if_neg hd, decide_eq_true_eq] at h4
  omega

end Alias29.PairLite.Tape.P1
