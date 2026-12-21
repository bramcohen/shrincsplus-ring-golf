import Uniform2754OrderedPhysUnion
import Uniform2754HighSourceOrderedRoles
/-!
UNTESTED (not built by the author).

Piece (31): `physCost` against the existing canonical role bound of the HighSource chain.

`HighSource.canonicalSize` already bounds the event "whole and the selected list has length `m`"
(`selectedSize i h hh m`) by `unitCap k * avg (fun y => sum_{g in widthRoutes k i h m} roleQuote k y i n hi g)`:
a union over the width routes (the review's shapes) of the role quotes (the placement prices).
The complete-class event of size class `m` (`m < 8`) is the event `selectedSize (m + 3)`, so:

* `completeClass_le_selectedSize`: for `m < 8` every outcome of the complete class lies in `selectedSize (m + 3)`;
* `physCost_le_canonical`: `Link.physCost k n j m <= unitCap k * avg (fun y => sum_g roleQuote ...)` for
  `m < 8`, `j < 44` and `j + min 11 (45 - j) <= 44` (dates up to 34; `canonicalSize`'s `last` hypothesis).

This is the containment half of the ordered `bound` for the exact classes (`m < 8`, i.e. sizes 3..10) with the
placement prices `roleQuote` the chain already proves; what remains is relating `roleQuote` to the review's
`T * assignFee` (the per-placement counting) and the open class `m = 8`.

Consumer: the `bound` hypothesis of `OrderedFinal.endpointPriced_final` via `OrderedPhysUnion.bound_of_union`.

No `sorry`.
-/
namespace Uniform2754.OrderedUnion
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem completeClass_le_selectedSize (k : Fin 3) (n j : ℕ) (m : Fin 9) (hm : m.val < 8) :
    ∀ b x,
      Return.OrbitBill.completeClass j (min 11 (45 - j)) (min_le_left ..) m k n b x →
      selectedSize j (min 11 (45 - j)) (min_le_left ..) (m.val + 3) k n b x := by
  intro b x e
  have c := Return.OrbitBill.counted k n j (min 11 (45 - j)) (min_le_left ..) x b m e
  exact ⟨e.1, c.2.1 hm⟩

theorem physCost_le_canonical (k : Fin 3) (n j : ℕ) (m : Fin 9) (hm : m.val < 8) (hi : j < 44)
    (last : j + min 11 (45 - j) ≤ 44) :
    Link.physCost k n j m ≤ Short2755.Primary.RootGame.Alias29.Load.unitCap k *
      avg (fun y => ∑ g ∈ widthRoutes k j (min 11 (45 - j)) (m.val + 3), roleQuote k y j n hi g) := by
  have h1 : Link.physCost k n j m ≤
      ∑ _u ∈ ({()} : Finset Unit),
        occurrenceCost (selectedSize j (min 11 (45 - j)) (min_le_left ..) (m.val + 3)) k n :=
    physCost_le_sum ({()} : Finset Unit)
      (fun _ => selectedSize j (min 11 (45 - j)) (min_le_left ..) (m.val + 3)) k n j m
      (fun b x e => ⟨(), mem_singleton_self _, completeClass_le_selectedSize k n j m hm b x e⟩)
  rw [Finset.sum_singleton] at h1
  exact h1.trans (canonicalSize k j hi (min_le_left ..) last (m.val + 3) (by omega))

#print axioms completeClass_le_selectedSize
#print axioms physCost_le_canonical

end Uniform2754.OrderedUnion
