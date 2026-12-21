import Uniform2754WorkerOrderedBooked
/-!
UNTESTED (not built by the author).

Piece (30): the booking hypothesis from a plain rational inequality.

`OrderedFinal.endpointPriced_final` asks, on every unprojected cell, for
`1 + ceil(O * (1025 * 1024)) <= endTicks`.  When the ordered price `O` and the booked ticks are known numbers the
natural thing to check is `O * (1025 * 1024) <= endTicks - 1`:

* `booking_of_le`: for `1 <= T`, `O * (1025 * 1024) <= (T - 1 : N)` gives `1 + ceil(O * (1025 * 1024)) <= T`
  (`Nat.ceil_le`, then arithmetic);
* `booking_cells_of_le`: the same on every unprojected cell of the archived table, in the exact shape of the
  `booking` hypothesis.

Consumer: the `booking` hypothesis of `OrderedFinal.endpointPriced_final` and of
`OrderedEndpointPriced.endpointPriced_of_ordered_price`.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem booking_of_le {O : ℚ} {T : ℕ} (hT : 1 ≤ T) (h : O * (1025 * 1024) ≤ ((T - 1 : ℕ) : ℚ)) :
    1 + ⌈O * (1025 * 1024)⌉₊ ≤ T := by
  have h1 : ⌈O * (1025 * 1024)⌉₊ ≤ T - 1 := Nat.ceil_le.mpr h
  omega

theorem booking_cells_of_le (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (hT : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      1 ≤ EndTable.endTicks k.val (e+1) j m.val)
    (h : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      O k (e+1) j m * (1025 * 1024) ≤ ((EndTable.endTicks k.val (e+1) j m.val - 1 : ℕ) : ℚ)) :
    ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      1 + ⌈O k (e+1) j m * (1025 * 1024)⌉₊ ≤ EndTable.endTicks k.val (e+1) j m.val :=
  fun k e j m hc hp => booking_of_le (hT k e j m hc hp) (h k e j m hc hp)

#print axioms booking_of_le
#print axioms booking_cells_of_le

end Uniform2754.PriceBridge
