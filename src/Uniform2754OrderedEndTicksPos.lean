import Uniform2754WorkerPriceBooked
/-!
UNTESTED (not built by the author).

Piece (56): `1 <= endTicks` at every projected cell, from the stored price table.

`PriceTable.check` asks `0 < r.ticks m` (with `r.ticks m = endTicks r.idx r.q (r.t-1) (m-3)`) for every size `m` of every
row, and `PriceTable.checked : rows.all check = true`.  A cell `proj k n j m` selects a row `r` and `m + 3 ∈ r.sizes`, so

* `one_le_endTicks_of_proj`: `proj k n j m → 1 <= EndTable.endTicks k.val n j m.val`.

This is the `1 <= endTicks` input of `Good` / `endpointPriced_of_good` on the PROJECTED cells (3261 of them).  The ordered
cells outside `proj` are not in the stored table; their `1 <= endTicks` is a separate input.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open PriceTable
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem one_le_endTicks_of_proj (k : Fin 3) (n j : ℕ) (m : Fin 9) (h : proj k n j m) :
    1 ≤ EndTable.endTicks k.val n j m.val := by
  obtain ⟨r, hr, hm⟩ := h
  obtain ⟨hmem, hidx, hq, ht⟩ := lookup_spec hr
  have hc : PriceTable.check r = true := List.all_eq_true.mp PriceTable.checked r hmem
  have hj : r.t - 1 = j := by omega
  have htk : r.ticks (m.val + 3) = EndTable.endTicks k.val n j m.val := by
    simp only [Row.ticks, Nat.add_sub_cancel, hj, hidx, hq]
  unfold PriceTable.check at hc
  rw [Bool.and_eq_true] at hc
  have h2 := of_decide_eq_true (List.all_eq_true.mp hc.2 (m.val + 3) hm)
  have h3 : 0 < r.ticks (m.val + 3) := h2.2.2.1
  rw [htk] at h3
  exact h3

#print axioms one_le_endTicks_of_proj

end Uniform2754.PriceBridge
