import Uniform2754HighEndpointSpanTen
/-!
UNTESTED (not built by the author).

`endpointPriced_of_rows`: the ledger interface `EndpointPriced` from the five facts that are still open
after `projectedSound_of_rows'` (every projected cell, date `j <= 35`) and `linkSuffices`:

* `range`: every projected cell has load `e + 1 <= 77`;
* `mass`: the probability side `MassBound` at the published row `Mt`;
* `fits`: the data side `RowFits` of that row under the review's row `M`;
* `OrderedSound` on the cells priced ordered;
* `BookedCovers`: the chosen branch's price is inside the booked ticks.

It adds no mathematics: it only fixes the exact list of what remains to be supplied, so each open
item can be worked on as its own piece.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical
namespace Link

open Finset
open scoped Classical
noncomputable section

/-- **`EndpointPriced` from the rows.** -/
theorem endpointPriced_of_rows (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ) (Mt : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (range : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → e + 1 ≤ 77)
    (mass : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m →
      MassBound k (e+1) j (Mt k (e+1) j))
    (fits : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m →
      RowFits k e j (Mt k (e+1) j) (T k (e+1) j) (M k (e+1) j))
    (ordered : OrderedSound proj O) (booked : BookedCovers proj T M O) :
    EndpointPriced :=
  linkSuffices proj T M O (projectedSound_of_rows' proj T M Mt range mass fits) ordered booked

#print axioms endpointPriced_of_rows

end
end Link
end Forest.Physical
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
