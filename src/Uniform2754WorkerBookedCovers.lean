import Uniform2754WorkerPriceBooked
/-!
UNTESTED (not built by the author).

`bookedCovers_of_ordered`: `Link.BookedCovers` for the archived price table (`PriceBridge.proj`, `T`, `M`),
given only the ordered half.  The projected half is `booked_projected`; what remains is that on the
cells the table does not select (the ordered cells) the ordered price `O` is inside the booked ticks.

Consumer: `PriceBridge.endpointPriced_of_table` (module `Uniform2754WorkerEndpointPriced`), whose `booked`
argument this discharges down to the single ordered-cell inequality `ordered_booked`.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

/-- **`BookedCovers` from the ordered cells.** -/
theorem bookedCovers_of_ordered (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (ordered_booked : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      O k (e+1) j m ≤ (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2 ^ 20) :
    Link.BookedCovers proj T M O := by
  intro k e j m hc
  by_cases hp : proj k (e+1) j m
  · rw [if_pos hp]
    exact booked_projected k (e+1) j m hp
  · rw [if_neg hp]
    exact ordered_booked k e j m hc hp

#print axioms bookedCovers_of_ordered

end Uniform2754.PriceBridge
