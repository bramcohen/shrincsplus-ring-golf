import Uniform2754OrderedPrice
import Uniform2754HighEndpointLink
/-!
UNTESTED (not built by the author).

Piece (14): the skeleton of `Link.OrderedSound` for the ordered branch, in terms of the ordered price pieces.

`orderedO price` is the review's ordered price `O` built from a per-load price `price k j m` (the sum of the fee
pieces `OrderedAssignFee`, `OrderedTerminalFee`, `laneFeeAt` ..., still to be assembled) through
`OrderedPrice.orderedPrice`: the price at the indexed load on the menu (`OrderedMenu`, `OrderedLoadIndex`),
nothing off it.  Lean date `j` is review date `t = j + 1`; the class `m : Fin 9` is size `m + 3`.

`orderedSound_of_bound` says exactly what `OrderedSound` needs and no more:

* `menu`: every cell the review does not price projected is on the ordered menu;
* `bound`: on those cells the weighted physical cost is at most the assembled price at the indexed load.

So the open content of `OrderedSound` is the per-cell inequality `bound`; the menu statement is a finite check
against `OrderedMenu`.

Consumer: `PriceBridge.endpointPriced_of_table` (`OrderedSound proj O`) once `price` is assembled.  Nothing else
uses it yet.

No `sorry`.
-/
namespace Uniform2754.OrderedSoundSkeleton
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Uniform2754.OrderedMenu Uniform2754.OrderedLoad Uniform2754.OrderedPrice

/-- The ordered price `O` of the review from a per-load price `price k j m` (`m` the size index). -/
def orderedO (price : Fin 3 → ℕ → ℕ → ℕ → ℚ) (k : Fin 3) (n j : ℕ) (m : Fin 9) : ℚ :=
  (orderedPrice (j + 1) (m.val + 3) n (price k j m.val)).getD 0

/-- On a menu cell `orderedO` is the price at the indexed load (the load itself from date 33). -/
theorem orderedO_eq {price : Fin 3 → ℕ → ℕ → ℕ → ℚ} {k : Fin 3} {n j : ℕ} {m : Fin 9}
    (h : orderedMenu (j + 1) (m.val + 3) n) :
    orderedO price k n j m = price k j m.val (if j + 1 ≤ 32 then indexLoad n else n) := by
  unfold orderedO
  simp only [orderedPrice_some h, Option.getD_some]

/-- **`OrderedSound` from the per-cell bound.** -/
theorem orderedSound_of_bound (proj : Fin 3 → ℕ → ℕ → Fin 9 → Prop)
    (price : Fin 3 → ℕ → ℕ → ℕ → ℚ)
    (menu : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      orderedMenu (j + 1) (m.val + 3) (e + 1))
    (bound : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.cellWeight k e j * Link.physCost k (e+1) j m ≤
        price k j m.val (if j + 1 ≤ 32 then indexLoad (e + 1) else e + 1)) :
    Link.OrderedSound proj (orderedO price) := by
  intro k e j m hc hp
  rw [orderedO_eq (menu k e j m hc hp)]
  exact bound k e j m hc hp

#print axioms orderedO_eq
#print axioms orderedSound_of_bound

end Uniform2754.OrderedSoundSkeleton
