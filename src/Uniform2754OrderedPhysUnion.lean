import Uniform2754OrderedOccurrenceUnion
import Uniform2754HighEndpointLink
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
/-!
UNTESTED (not built by the author).

Piece (28): the union bound at the level of `Link.physCost`, and the shape of the `bound` hypothesis of
`OrderedSoundSkeleton.orderedSound_of_bound` / `OrderedEndpointPriced` that it leaves.

* `physCost_le_sum`: if every outcome of the complete-class event lies in one of the placement events `q i`
  (`i` in `s`), then `physCost k n j m <= sum_{i in s} occurrenceCost (q i) k n`
  (`OrderedOccurrenceUnion.occurrenceCost_union_cap` at `completeClass j (min 11 (45 - j)) _ m`);
* `cellWeight_nonneg`: `0 <= cellWeight k e j` (from `weightBy_nonneg`);
* `bound_of_union`: containment plus `cellWeight * (sum of placement costs) <= price` gives
  `cellWeight * physCost <= price`.

What remains for `bound` after this: (i) the containment (complete class implies some placement event) and
(ii) `cellWeight * sum_i occurrenceCost (q i) <= price` (the per-placement counting, which is the fee).

Consumer: the `bound` hypothesis of `OrderedEndpointPriced.endpointPriced_of_ordered_price` and of
`OrderedSoundSkeleton.orderedSound_of_bound`.

No `sorry`.
-/
namespace Uniform2754.OrderedUnion
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry (occurrenceCost Occurrence occurrenceCost_union_cap)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.OrbitBill (completeClass)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem physCost_le_sum {ι : Type} (s : Finset ι) (q : ι → Occurrence) (k : Fin 3) (n j : ℕ) (m : Fin 9)
    (h : ∀ a r, completeClass j (min 11 (45 - j)) (min_le_left ..) m k n a r → ∃ i ∈ s, q i k n a r) :
    Link.physCost k n j m ≤ ∑ i ∈ s, occurrenceCost (q i) k n :=
  occurrenceCost_union_cap s _ q k n h

theorem cellWeight_nonneg (k : Fin 3) (e j : ℕ) : 0 ≤ Link.cellWeight k e j := by
  unfold Link.cellWeight
  split_ifs
  · exact weightBy_nonneg _ _ _
  · exact weightBy_nonneg _ _ _

theorem bound_of_union {ι : Type} (s : Finset ι) (q : ι → Occurrence) (k : Fin 3) (e j : ℕ) (m : Fin 9) {P : ℚ}
    (h : ∀ a r, completeClass j (min 11 (45 - j)) (min_le_left ..) m k (e + 1) a r → ∃ i ∈ s, q i k (e + 1) a r)
    (hP : Link.cellWeight k e j * ∑ i ∈ s, occurrenceCost (q i) k (e + 1) ≤ P) :
    Link.cellWeight k e j * Link.physCost k (e + 1) j m ≤ P :=
  (mul_le_mul_of_nonneg_left (physCost_le_sum s q k (e + 1) j m h) (cellWeight_nonneg k e j)).trans hP

#print axioms physCost_le_sum
#print axioms cellWeight_nonneg
#print axioms bound_of_union

end Uniform2754.OrderedUnion
