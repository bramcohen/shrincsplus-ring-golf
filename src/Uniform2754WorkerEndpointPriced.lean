import Uniform2754HighEndpointProfileRow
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
ticks inequality.  With `HighEndpointProfileRow`'s split, `CensusRow` is replaced by the named claim
`CensusMass` (published per-profile masses bound the census) and the decidable `ProfileFits`:
`endpointPriced_of_profiles` and `endpointPriced_of_table_profiles` take those instead.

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

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full in
/-- **`EndpointPriced` from the per-profile masses.** -/
theorem endpointPriced_of_profiles (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (T : Fin 3 → ℕ → ℕ → ℚ) (M : Fin 3 → ℕ → ℕ → ℕ → ℚ) (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (mass : Fin 3 → ℕ → ℕ → Profile → ℚ)
    (range : ∀ k e j (m : Fin 9), Cell k e j m → proj k (e+1) j m → e + 1 ≤ 77)
    (a : CensusMass proj mass) (b : ProfileFits proj T M mass)
    (ordered : OrderedSound proj O) (booked : BookedCovers proj T M O) :
    EndpointPriced :=
  linkSuffices proj T M O (projectedSound_of_profiles proj T M mass range a b) ordered booked

#print axioms endpointPriced_of_profiles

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

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full in
/-- **`EndpointPriced` for the archived table**, from per-profile masses (`CensusMass`, `ProfileFits`). -/
theorem endpointPriced_of_table_profiles (O : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (mass : Fin 3 → ℕ → ℕ → Profile → ℚ)
    (a : Link.CensusMass proj mass) (b : Link.ProfileFits proj T M mass)
    (ordered : Link.OrderedSound proj O)
    (ordered_booked : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      O k (e+1) j m ≤ (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2 ^ 20) :
    Link.EndpointPriced :=
  Link.endpointPriced_of_profiles proj T M O mass range_of_proj a b ordered
    (bookedCovers_of_ordered O ordered_booked)

#print axioms endpointPriced_of_table_profiles

end Uniform2754.PriceBridge
