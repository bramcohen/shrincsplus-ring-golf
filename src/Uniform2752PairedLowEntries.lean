import Uniform2754PairedLowCache
set_option autoImplicit false

/- 2,752 copy of the generic `test_entries` (no numeral, no table): a passing `test B C lo n` makes every
nonzero digit of column table `C` equal `B false f k x y z + 1`. Identical statement and proof to the
Uniform2754PairedLowEntries on bramcohen/amine; only the namespace differs so both can coexist.
Imports Uniform2754PairedLowCache, which is on main. -/
namespace Alias29.PairLite.Tape.P1.R2752
open FastRows Alias29.PairLite.Tape.P1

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

#print axioms test_entries
end Alias29.PairLite.Tape.P1.R2752
