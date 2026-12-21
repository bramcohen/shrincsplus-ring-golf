import Uniform2754WorkerPriceBridge
import Uniform2754HighEndpointLink
/-!
UNTESTED (not built by the author).

The `range` hypothesis of `Link.endpointPriced_of_rows` (`e + 1 <= 77` at every projected cell) is not a
fact about `Link.Cell` at all: it comes from the price table.  Every published row passes
`PriceTable.check`, whose first line includes `r.q <= 77`, and `proj k n j m` means some row has
`r.q = n`.  So `proj k n j m` gives `n <= 77`.

* `row_q_le`: every row of the table has load at most 77 (from `PriceTable.checked`);
* `proj_q_le`: `proj k n j m` gives `n <= 77`;
* `range_of_proj`: exactly the shape of the `range` argument.

Consumer: `Link.endpointPriced_of_rows` / `projectedSound_of_rows'` `range` argument for `PriceBridge.proj`.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open PriceTable
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

/-- Every row of the table has load at most 77. -/
theorem row_q_le {r : Row} (hr : r ∈ rows) : r.q ≤ 77 := by
  have h := List.all_eq_true.mp checked r hr
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, _, h77, _⟩, _⟩ := h
  exact h77

/-- A selected cell has load at most 77. -/
theorem proj_q_le {k : Fin 3} {n j : ℕ} {m : Fin 9} (h : proj k n j m) : n ≤ 77 := by
  obtain ⟨r, hr, _⟩ := h
  obtain ⟨hmem, _, hq, _⟩ := lookup_spec hr
  rw [← hq]
  exact row_q_le hmem

/-- The `range` argument of `endpointPriced_of_rows`, for the archived table. -/
theorem range_of_proj :
    ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → proj k (e+1) j m → e + 1 ≤ 77 :=
  fun _ _ _ _ _ h => proj_q_le h

#print axioms row_q_le
#print axioms proj_q_le
#print axioms range_of_proj

end Uniform2754.PriceBridge
