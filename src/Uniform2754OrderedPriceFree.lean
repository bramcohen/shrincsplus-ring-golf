import Uniform2754OrderedFinal
import Uniform2754OrderedBooking
/-!
UNTESTED (not built by the author).

Piece (46): the price and the booking of the ordered branch collapse into ONE per-class statement.

`endpointPriced_final` takes a price `price k j m q` (one value per load class) with two hypotheses on it: `bound`
(weighted physical cost at most the price) and `booking` (the price in ticks within the booked ticks).  Nothing fixes the
price except these two, so the price can be eliminated: a price exists iff, for each class `(k, j, m, q)` of cells with
the same indexed load, some number `P` is above every weighted physical cost of the class and, in ticks, below every
booked tick count of the class.

* `Good k j mv q P`: that statement for one class (the booked ticks are at least one);
* `endpointPriced_of_good`: `Link.EndpointPriced` from `CensusMass` and `forall k j mv q, exists P, Good k j mv q P`.

So the data of the ordered branch is the physical statement alone (the worst weighted cost in each class against the
smallest booked ticks in the class), together with `CensusMass`; no price table is assembled.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

/-- One load class `(k, j, m, q)`: `P` bounds the weighted physical costs above and the booked ticks below. -/
def Good (k : Fin 3) (j mv q : ℕ) (P : ℚ) : Prop :=
  ∀ (e : ℕ) (m : Fin 9), m.val = mv → Link.Cell k e j m → ¬ proj k (e+1) j m →
    (if j + 1 ≤ 32 then Uniform2754.OrderedLoad.indexLoad (e + 1) else e + 1) = q →
      Link.cellWeight k e j * Link.physCost k (e+1) j m ≤ P ∧
      P * (1025 * 1024) ≤ ((EndTable.endTicks k.val (e+1) j m.val - 1 : ℕ) : ℚ) ∧
      1 ≤ EndTable.endTicks k.val (e+1) j m.val

theorem endpointPriced_of_good
    (a : Link.CensusMass proj (ProfileFit.massFn ProfileFit.massRows))
    (ex : ∀ (k : Fin 3) (j mv q : ℕ), ∃ P : ℚ, Good k j mv q P) :
    Link.EndpointPriced := by
  have hg := fun (k : Fin 3) (j mv q : ℕ) => (ex k j mv q).choose_spec
  refine endpointPriced_final (fun k j mv q => (ex k j mv q).choose) a ?_ ?_
  · intro k e j m hc hp
    exact (hg k j m.val _ e m rfl hc hp rfl).1
  · intro k e j m hc hp
    obtain ⟨_, h2, h3⟩ := hg k j m.val (if j + 1 ≤ 32 then Uniform2754.OrderedLoad.indexLoad (e + 1) else e + 1)
      e m rfl hc hp rfl
    rw [Uniform2754.OrderedSoundSkeleton.orderedO_eq
      (Uniform2754.OrderedMenu.menu_of_coverage coverage_holds size_coverage_holds hc hp)]
    exact booking_of_le h3 h2

#print axioms endpointPriced_of_good

end Uniform2754.PriceBridge
