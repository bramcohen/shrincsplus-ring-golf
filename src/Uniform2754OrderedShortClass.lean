import Uniform2754OrderedPhysUnion
import Uniform2754HighSourceOrbitClasses
/-!
UNTESTED (not built by the author).

Piece (32): `physCost` against `OrbitBill.shortClass`, which needs no `last` hypothesis.

`HighSource.Return.OrbitBill.shortClass` bounds the complete class of size class `j < 8` directly:
`occurrenceCost (completeClass i h hh j) k n <= unitCap k * avg (fun y => sum_{g in templates h (j + 3)} roleQuote k y i n hi g)`
for `i < 44` and `h <= 11` only.  `OrderedCanonical.physCost_le_canonical` went through `canonicalSize`, which needs
`i + h <= 44`; here every date `j < 44` is covered, in particular dates 34, 35 and 36, with the unfiltered `templates`.

* `physCost_le_short`: for `m < 8` and `j < 44`,
  `Link.physCost k n j m <= unitCap k * avg (fun y => sum_{g in templates (min 11 (45 - j)) (m + 3)} roleQuote k y j n hi g)`.

Consumer: the `bound` hypothesis of `OrderedFinal.endpointPriced_final` (containment half for the exact classes).

No `sorry`.
-/
namespace Uniform2754.OrderedUnion
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem physCost_le_short (k : Fin 3) (n j : ℕ) (m : Fin 9) (hm : m.val < 8) (hi : j < 44) :
    Link.physCost k n j m ≤ Load.unitCap k *
      avg (fun y => ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j n hi g) :=
  Return.OrbitBill.shortClass k n j (min 11 (45 - j)) (min_le_left ..) hi m hm

#print axioms physCost_le_short

end Uniform2754.OrderedUnion
