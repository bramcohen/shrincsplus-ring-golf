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

* `good_of_cross`, `endpointPriced_of_cross`: the existential `P` is not needed either: because `e + 1 <= 77` each class
  is finite, so the class maximum exists, and `Good` follows from the PAIRWISE statement that every weighted cost of the
  class is within the booked ticks of every cell of the class (plus `1 <= endTicks`).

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

/-- The load at which a cell of date `j` and end `e` is priced. -/
def loadAt (j e : ℕ) : ℕ := if j + 1 ≤ 32 then Uniform2754.OrderedLoad.indexLoad (e + 1) else e + 1

/-- The cells have `e + 1 <= 77`, so each class is finite and the class maximum exists: `Good` follows from the
pairwise statement "every weighted cost is within every booked tick count of its class". -/
theorem good_of_cross (k : Fin 3) (j mv q : ℕ)
    (cross : ∀ (e e' : ℕ) (m : Fin 9), m.val = mv → Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.Cell k e' j m → ¬ proj k (e'+1) j m → loadAt j e = loadAt j e' →
      Link.cellWeight k e j * Link.physCost k (e+1) j m * (1025 * 1024) ≤
        ((EndTable.endTicks k.val (e'+1) j m.val - 1 : ℕ) : ℚ))
    (one : ∀ (e : ℕ) (m : Fin 9), m.val = mv → Link.Cell k e j m → ¬ proj k (e+1) j m →
      1 ≤ EndTable.endTicks k.val (e+1) j m.val) :
    ∃ P : ℚ, Good k j mv q P := by
  classical
  by_cases hne : ∃ (e : ℕ) (m : Fin 9), m.val = mv ∧ Link.Cell k e j m ∧ ¬ proj k (e+1) j m ∧ loadAt j e = q
  · obtain ⟨e0, m0, hm0, hc0, hp0, hl0⟩ := hne
    have hmem : e0 ∈ (Finset.range 77).filter
        (fun e => Link.Cell k e j m0 ∧ ¬ proj k (e+1) j m0 ∧ loadAt j e = q) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hc0, hp0, hl0⟩
      have := (Uniform2754.OrderedMenu.cell_range hc0).2.1
      omega
    obtain ⟨e1, he1, hmax⟩ := Finset.exists_max_image _
      (fun e => Link.cellWeight k e j * Link.physCost k (e+1) j m0) ⟨e0, hmem⟩
    obtain ⟨_, hc1, hp1, hl1⟩ := Finset.mem_filter.mp he1
    refine ⟨Link.cellWeight k e1 j * Link.physCost k (e1+1) j m0, ?_⟩
    intro e m hm hc hp hl
    have hmm : m = m0 := Fin.ext (hm.trans hm0.symm)
    subst hmm
    refine ⟨hmax e (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hc, hp, hl⟩),
      cross e1 e _ hm hc1 hp1 hc hp (hl1.trans hl.symm), one e _ hm hc hp⟩
    have := (Uniform2754.OrderedMenu.cell_range hc).2.1
    omega
  · exact ⟨0, fun e m hm hc hp hl => absurd ⟨e, m, hm, hc, hp, hl⟩ hne⟩

theorem endpointPriced_of_cross
    (a : Link.CensusMass proj (ProfileFit.massFn ProfileFit.massRows))
    (cross : ∀ (k : Fin 3) (j mv : ℕ) (e e' : ℕ) (m : Fin 9), m.val = mv → Link.Cell k e j m →
      ¬ proj k (e+1) j m → Link.Cell k e' j m → ¬ proj k (e'+1) j m → loadAt j e = loadAt j e' →
      Link.cellWeight k e j * Link.physCost k (e+1) j m * (1025 * 1024) ≤
        ((EndTable.endTicks k.val (e'+1) j m.val - 1 : ℕ) : ℚ))
    (one : ∀ (k : Fin 3) (j mv : ℕ) (e : ℕ) (m : Fin 9), m.val = mv → Link.Cell k e j m →
      ¬ proj k (e+1) j m → 1 ≤ EndTable.endTicks k.val (e+1) j m.val) :
    Link.EndpointPriced :=
  endpointPriced_of_good a fun k j mv q => good_of_cross k j mv q (cross k j mv) (one k j mv)

#print axioms good_of_cross
#print axioms endpointPriced_of_cross

end Uniform2754.PriceBridge
