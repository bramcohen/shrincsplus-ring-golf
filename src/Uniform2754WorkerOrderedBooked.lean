import Uniform2754WorkerBookedCovers
/-!
UNTESTED (not built by the author).

The ordered-cell ticks inequality of `endpointPriced_of_table` follows from how the review books ticks:
"`used = min(projected, ordered)`, and books `usedTicks = 1 + ceil(used * 1025 * 1024)` ticks"
(`HighEndpointLink`, THE MODEL).  So on a cell priced ordered, any booking `endTicks >= 1 + ceil(O * 1025 * 1024)`
gives `O <= endTicks / 2^20`, exactly the step `sub_one_div_le` already makes for the projected cells.

* `ordered_le_of_booking`: the scalar step, `1 + ceil(O * 1025 * 1024) <= T` gives `O <= T / 2^20`;
* `ordered_booked_of_booking`: the same for every ordered cell of the archived table, producing the
  `ordered_booked` hypothesis of `PriceBridge.bookedCovers_of_ordered` and `endpointPriced_of_table`.

What remains of that hypothesis is the booking inequality itself, `1 + ceil(O * 1025 * 1024) <= endTicks`
on the ordered cells (data of the booked ledger, the ordered half of the ticks table).

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

/-- The booking rule `T >= 1 + ceil(O * 1025 * 1024)` bounds `O` by `T / 2^20`. -/
theorem ordered_le_of_booking {O : ℚ} {T : ℕ} (h : 1 + ⌈O * (1025 * 1024)⌉₊ ≤ T) :
    O ≤ (T : ℚ) / 2 ^ 20 := by
  have h1 : O * (1025 * 1024) ≤ (⌈O * (1025 * 1024)⌉₊ : ℚ) := Nat.le_ceil _
  have h2 : (1 : ℚ) + (⌈O * (1025 * 1024)⌉₊ : ℚ) ≤ (T : ℚ) := by exact_mod_cast h
  have hx : (0 : ℚ) ≤ (T : ℚ) := Nat.cast_nonneg _
  have h3 : O ≤ ((T : ℚ) - 1) / (1025 * 1024) := by
    rw [le_div_iff₀ (by norm_num)]
    linarith
  exact h3.trans (sub_one_div_le _ hx)

/-- The ordered-cell ticks inequality from the booking rule on the ordered cells. -/
theorem ordered_booked_of_booking (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (booking : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      1 + ⌈O k (e+1) j m * (1025 * 1024)⌉₊ ≤ EndTable.endTicks k.val (e+1) j m.val) :
    ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      O k (e+1) j m ≤ (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2 ^ 20 :=
  fun k e j m hc hp => ordered_le_of_booking (booking k e j m hc hp)

#print axioms ordered_le_of_booking
#print axioms ordered_booked_of_booking

end Uniform2754.PriceBridge
