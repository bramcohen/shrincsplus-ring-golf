import Uniform2754OrderedFinal
import Uniform2754OrderedAvgStep
/-!
UNTESTED (not built by the author).

Piece (43): the `bound` hypothesis of `OrderedFinal.endpointPriced_final` from per-cell quote bounds.

`bound_of_short_uniform` (`OrderedAvgStep`) gives `cellWeight * physCost <= P` on a menu cell from a ticket-uniform `R` with
`sum_{g in templates ..} roleQuote k y j (e + 1) hi g <= R`, and `cellWeight * (unitCap * R) <= P`.  The menu of every
unprojected cell is `menu_of_coverage coverage_holds size_coverage_holds`, so for the archived table:

* `bound_of_quotes`: from a family `R` with the two per-cell inequalities (`hy` the quote bound for every ticket,
  `hR` the price bound at the indexed load), the exact `bound` hypothesis of `endpointPriced_final`;
* `endpointPriced_of_quotes`: `Link.EndpointPriced` from `CensusMass`, `hy`, `hR` and `booking`.

So what is left of the ordered branch is exactly three data items: `CensusMass`, the per-cell ceilings `R` with `hy` and
`hR` (the review's shape, suffix and prefix tables), and `booking`.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource

theorem bound_of_quotes (price : Fin 3 → ℕ → ℕ → ℕ → ℚ) (R : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (hy : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      ∀ hi : j < 44, ∀ y : _root_.Alias29.Digest.Ticket,
        ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j (e + 1) hi g ≤ R k e j m)
    (hR : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.cellWeight k e j * (Short2755.Primary.RootGame.Alias29.Load.unitCap k * R k e j m) ≤
        price k j m.val (if j + 1 ≤ 32 then Uniform2754.OrderedLoad.indexLoad (e + 1) else e + 1)) :
    ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.cellWeight k e j * Link.physCost k (e+1) j m ≤
        price k j m.val (if j + 1 ≤ 32 then Uniform2754.OrderedLoad.indexLoad (e + 1) else e + 1) :=
  fun k e j m hc hp =>
    Uniform2754.OrderedUnion.bound_of_short_uniform k e j m
      (Uniform2754.OrderedMenu.menu_of_coverage coverage_holds size_coverage_holds hc hp)
      (hy k e j m hc hp) (hR k e j m hc hp)

theorem endpointPriced_of_quotes (price : Fin 3 → ℕ → ℕ → ℕ → ℚ) (R : Fin 3 → ℕ → ℕ → Fin 9 → ℚ)
    (a : Link.CensusMass proj (ProfileFit.massFn ProfileFit.massRows))
    (hy : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      ∀ hi : j < 44, ∀ y : _root_.Alias29.Digest.Ticket,
        ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j (e + 1) hi g ≤ R k e j m)
    (hR : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.cellWeight k e j * (Short2755.Primary.RootGame.Alias29.Load.unitCap k * R k e j m) ≤
        price k j m.val (if j + 1 ≤ 32 then Uniform2754.OrderedLoad.indexLoad (e + 1) else e + 1))
    (booking : ∀ (k : Fin 3) e j (m : Fin 9), Link.Cell k e j m → ¬ proj k (e+1) j m →
      1 + ⌈Uniform2754.OrderedSoundSkeleton.orderedO price k (e+1) j m * (1025 * 1024)⌉₊ ≤
        EndTable.endTicks k.val (e+1) j m.val) :
    Link.EndpointPriced :=
  endpointPriced_final price a (bound_of_quotes price R hy hR) booking

#print axioms bound_of_quotes
#print axioms endpointPriced_of_quotes

end Uniform2754.PriceBridge
