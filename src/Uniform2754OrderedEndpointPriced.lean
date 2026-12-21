import Uniform2754WorkerEndpointPriced
import Uniform2754WorkerOrderedBooked
import Uniform2754OrderedSoundSkeleton
/-!
UNTESTED (not built by the author).

Piece (24): `EndpointPriced` for the archived table with the ordered side written out as an assembled price.  Glue of

* `PriceBridge.endpointPriced_of_table` (census row, `OrderedSound`, ordered-cell ticks),
* `OrderedSoundSkeleton.orderedSound_of_bound` (`OrderedSound` from the menu and the per-cell bound),
* `PriceBridge.ordered_booked_of_booking` (ticks from the booking rule).

`endpointPriced_of_ordered_price` states exactly what remains for the archived table, with the ordered price
`orderedO price` built from any per-load price `price k j m load`:

* `row`: the census row `CensusRow proj T M` (projected side; Dan/w5);
* `menu`: every unprojected cell is on the ordered menu (`OrderedMenuCheck` reduces it to size and load facts);
* `bound`: `cellWeight * physCost <= price k j m (indexed load)` on those cells (the union bound:
  `OrderedOccurrenceUnion`, `OrderedShapesSum`; the placement counting is the open content);
* `booking`: the ledger inequality `1 + ceil(O * 1025 * 1024) <= endTicks` on the ordered cells.

Consumer: the single statement of the remaining obligations of `EndpointPriced` on the archived table; closing the
four hypotheses closes `EndpointPriced`.  Nothing else uses it yet.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Uniform2754.OrderedLoad

theorem endpointPriced_of_ordered_price (price : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (row : Link.CensusRow proj T M)
    (menu : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Uniform2754.OrderedMenu.orderedMenu (j + 1) (m.val + 3) (e + 1))
    (bound : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.cellWeight k e j * Link.physCost k (e+1) j m ≤
        price k j m.val (if j + 1 ≤ 32 then indexLoad (e + 1) else e + 1))
    (booking : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      1 + ⌈Uniform2754.OrderedSoundSkeleton.orderedO price k (e+1) j m * (1025 * 1024)⌉₊ ≤
        EndTable.endTicks k.val (e+1) j m.val) :
    Link.EndpointPriced :=
  endpointPriced_of_table (Uniform2754.OrderedSoundSkeleton.orderedO price) row
    (Uniform2754.OrderedSoundSkeleton.orderedSound_of_bound proj price menu bound)
    (ordered_booked_of_booking (Uniform2754.OrderedSoundSkeleton.orderedO price) booking)

#print axioms endpointPriced_of_ordered_price

end Uniform2754.PriceBridge
