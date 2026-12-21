import Uniform2754OrderedCoverageCheck
import Uniform2754WorkerProfileFitAll
/-!
UNTESTED (not built by the author).

Piece (29): `EndpointPriced` for the archived table with everything that is already proved plugged in.

* the projected side: `ProfileFit.profileFits_table` (CH34, per-profile masses fit the table rows);
* the menu side: `coverage_holds` and `size_coverage_holds` (the table covers every cell the ordered menu needs),
  through `OrderedMenu.menu_of_coverage`;
* the ordered side: `orderedSound_of_bound` and `ordered_booked_of_booking` for any per-load price.

`endpointPriced_final` therefore has exactly three hypotheses left, for any `price`:

1. `a : CensusMass proj (massFn massRows)`  (the generator's masses bound the true census; Dan, CH38);
2. `bound`   `cellWeight * physCost <= price` at the indexed load on the unprojected cells
   (`OrderedPhysUnion.bound_of_union` reduces it to the containment and the per-placement counting);
3. `booking` `1 + ceil(orderedO price * 1025 * 1024) <= endTicks` on the unprojected cells.

Consumer: the single statement of what remains of `EndpointPriced` on the archived table.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem endpointPriced_final (price : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (a : Link.CensusMass proj (ProfileFit.massFn ProfileFit.massRows))
    (bound : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.cellWeight k e j * Link.physCost k (e+1) j m ≤
        price k j m.val (if j + 1 ≤ 32 then Uniform2754.OrderedLoad.indexLoad (e + 1) else e + 1))
    (booking : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      1 + ⌈Uniform2754.OrderedSoundSkeleton.orderedO price k (e+1) j m * (1025 * 1024)⌉₊ ≤
        EndTable.endTicks k.val (e+1) j m.val) :
    Link.EndpointPriced := by
  have menu : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Uniform2754.OrderedMenu.orderedMenu (j + 1) (m.val + 3) (e + 1) :=
    fun k e j m h hu => Uniform2754.OrderedMenu.menu_of_coverage coverage_holds size_coverage_holds h hu
  have ordered : Link.OrderedSound proj (Uniform2754.OrderedSoundSkeleton.orderedO price) :=
    Uniform2754.OrderedSoundSkeleton.orderedSound_of_bound proj price menu bound
  exact endpointPriced_of_table_profiles (Uniform2754.OrderedSoundSkeleton.orderedO price)
    (ProfileFit.massFn ProfileFit.massRows) a ProfileFit.profileFits_table ordered
    (ordered_booked_of_booking (Uniform2754.OrderedSoundSkeleton.orderedO price) booking)

#print axioms endpointPriced_final

end Uniform2754.PriceBridge
