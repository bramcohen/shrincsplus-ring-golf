import Uniform2754HighEndpointCensusRow
import Uniform2754WorkerBookedCovers
import Uniform2754WorkerRangeLoad
/-!
UNTESTED (not built by the author).

`MassBound` and the nonnegativity half of `RowFits` are already theorems on main (`massCensus`,
`censusRowNN`, used inside `projectedSound_of_census`).  So the projected side has exactly one open
statement, `Link.CensusRow` (which `HighEndpointProfileRow` splits per profile).  This module closes the
chain around it:

* `Link.endpointPriced_of_census`: `EndpointPriced` from `CensusRow`, the load bound, `OrderedSound`
  and `BookedCovers` (supersedes my earlier `endpointPriced_of_rows`, which asked for `MassBound`
  and `RowFits` separately);
* `PriceBridge.endpointPriced_of_table`: the same for the archived table `proj`, `T`, `M`, with the load
  bound from `range_of_proj` and `BookedCovers` from `bookedCovers_of_ordered`.

What remains for the archived table: `CensusRow proj T M`, `OrderedSound proj O` and the ordered-cell
ticks inequality.

No `sorry`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
namespace Forest.Physical
namespace Link

noncomputable section

/-- **`EndpointPriced` from the census row.** -/
theorem endpointPriced_of_census (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ) (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (range : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → e + 1 ≤ 77)
    (row : CensusRow proj T M) (ordered : OrderedSound proj O) (booked : BookedCovers proj T M O) :
    EndpointPriced :=
  linkSuffices proj T M O (projectedSound_of_census proj T M range row) ordered booked

#print axioms endpointPriced_of_census

end
end Link
end Forest.Physical
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

/-- **`EndpointPriced` for the archived table**, from the census row, the ordered cells and their ticks. -/
theorem endpointPriced_of_table (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (row : Link.CensusRow proj T M) (ordered : Link.OrderedSound proj O)
    (ordered_booked : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      O k (e+1) j m ≤ (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2 ^ 20) :
    Link.EndpointPriced :=
  Link.endpointPriced_of_census proj T M O range_of_proj row ordered
    (bookedCovers_of_ordered O ordered_booked)

#print axioms endpointPriced_of_table

end Uniform2754.PriceBridge
