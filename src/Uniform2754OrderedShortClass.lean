import Uniform2754OrderedPhysUnion
import Uniform2754OrderedMenu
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

* `lt_eight_of_menu`: a cell the ordered menu prices (`orderedMenu (j + 1) (m + 3) q`) has `m < 8`, since
  `maxSize t <= 10`; so the class `m = 8` (selected length 11 or more, always projected) never reaches `bound`;
* `physCost_le_short_of_menu`: `physCost_le_short` for a menu cell, with `j < 44` from `j + 1 <= 36`;
* `bound_of_short`: the weighted form, `cellWeight k e j * physCost <= P` as soon as
  `cellWeight k e j * (unitCap k * avg (sum_{g in templates ..} roleQuote ..)) <= P` on a menu cell (`n = e + 1`);
  the quote-side inequality is the only content left (it is where `T * assignFee` of the review enters).

Consumer: the `bound` hypothesis of `OrderedFinal.endpointPriced_final` (containment half for the exact classes).

No `sorry`.
-/
namespace Uniform2754.OrderedUnion
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem physCost_le_short (k : Fin 3) (n j : ℕ) (m : Fin 9) (hm : m.val < 8) (hi : j < 44) :
    Link.physCost k n j m ≤ Short2755.Primary.RootGame.Alias29.Load.unitCap k *
      avg (fun y => ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j n hi g) :=
  Return.OrbitBill.shortClass k n j (min 11 (45 - j)) (min_le_left ..) hi m hm

theorem lt_eight_of_menu {j q : ℕ} {m : Fin 9}
    (h : Uniform2754.OrderedMenu.orderedMenu (j + 1) (m.val + 3) q) : m.val < 8 := by
  have := Uniform2754.OrderedMenu.maxSize_le_ten (j + 1)
  have h4 := h.2.2.2.1
  omega

theorem physCost_le_short_of_menu (k : Fin 3) (n j : ℕ) (m : Fin 9) {q : ℕ}
    (h : Uniform2754.OrderedMenu.orderedMenu (j + 1) (m.val + 3) q) :
    ∃ hi : j < 44, Link.physCost k n j m ≤ Short2755.Primary.RootGame.Alias29.Load.unitCap k *
      avg (fun y => ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j n hi g) := by
  have hj : j < 44 := by have := h.2.1; omega
  exact ⟨hj, physCost_le_short k n j m (lt_eight_of_menu h) hj⟩

theorem bound_of_short (k : Fin 3) (e j : ℕ) (m : Fin 9) {q : ℕ} {P : ℚ}
    (h : Uniform2754.OrderedMenu.orderedMenu (j + 1) (m.val + 3) q)
    (quote : ∀ hi : j < 44, Link.cellWeight k e j * (Short2755.Primary.RootGame.Alias29.Load.unitCap k *
      avg (fun y => ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j (e + 1) hi g)) ≤ P) :
    Link.cellWeight k e j * Link.physCost k (e + 1) j m ≤ P := by
  obtain ⟨hi, hc⟩ := physCost_le_short_of_menu k (e + 1) j m h
  exact (mul_le_mul_of_nonneg_left hc (cellWeight_nonneg k e j)).trans (quote hi)

#print axioms physCost_le_short
#print axioms lt_eight_of_menu
#print axioms physCost_le_short_of_menu
#print axioms bound_of_short

end Uniform2754.OrderedUnion
