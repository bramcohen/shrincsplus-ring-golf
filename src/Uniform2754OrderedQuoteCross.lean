import Uniform2754OrderedPriceFree
import Uniform2754OrderedAvgStep
/-!
UNTESTED (not built by the author).

Piece (48): the pairwise class statement of `OrderedPriceFree.endpointPriced_of_cross` in terms of ROLE QUOTES.

`endpointPriced_of_cross` needs, for cells `e`, `e'` of one load class, `cellWeight * physCost * (1025 * 1024) <= endTicks - 1`.
On a menu cell `OrderedAvgStep.bound_of_short_uniform` bounds `cellWeight * physCost` by `cellWeight * (unitCap * R)` for any
ticket-uniform ceiling `R` of the template quotes.  So:

* `cross_of_quotes`: from a ceiling `R e` for every cell `e` of the class (the quote of every ticket is at most `R e`) and
  the pairwise inequality `cellWeight k e j * (unitCap k * R e) * (1025 * 1024) <= endTicks k (e' + 1) j m - 1`, the pairwise
  statement for the class follows.  The date `j < 44` is needed (the quotes are indexed by it).

So the data of the ordered branch is a table of quote ceilings `R` (the review's quote numbers) compared with booked ticks,
and nothing else; the menu is `menu_of_coverage`.

No `sorry`.
-/
namespace Uniform2754.PriceBridge
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem cross_of_quotes (k : Fin 3) (j mv : ℕ) (hj : j < 44) (R : ℕ → ℚ)
    (hy : ∀ (e : ℕ) (m : Fin 9), m.val = mv → Link.Cell k e j m → ¬ proj k (e+1) j m →
      ∀ y : _root_.Alias29.Digest.Ticket,
        ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j (e + 1) hj g ≤ R e)
    (hc : ∀ (e e' : ℕ) (m : Fin 9), m.val = mv → Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.Cell k e' j m → ¬ proj k (e'+1) j m → loadAt j e = loadAt j e' →
      Link.cellWeight k e j * (Short2755.Primary.RootGame.Alias29.Load.unitCap k * R e) * (1025 * 1024) ≤
        ((EndTable.endTicks k.val (e'+1) j m.val - 1 : ℕ) : ℚ)) :
    ∀ (e e' : ℕ) (m : Fin 9), m.val = mv → Link.Cell k e j m → ¬ proj k (e+1) j m →
      Link.Cell k e' j m → ¬ proj k (e'+1) j m → loadAt j e = loadAt j e' →
      Link.cellWeight k e j * Link.physCost k (e+1) j m * (1025 * 1024) ≤
        ((EndTable.endTicks k.val (e'+1) j m.val - 1 : ℕ) : ℚ) := by
  intro e e' m hm hce hpe hce' hpe' hl
  have hb : Link.cellWeight k e j * Link.physCost k (e + 1) j m ≤
      Link.cellWeight k e j * (Short2755.Primary.RootGame.Alias29.Load.unitCap k * R e) :=
    Uniform2754.OrderedUnion.bound_of_short_uniform k e j m
      (Uniform2754.OrderedMenu.menu_of_coverage coverage_holds size_coverage_holds hce hpe)
      (fun hi y => hy e m hm hce hpe y) le_rfl
  exact (mul_le_mul_of_nonneg_right hb (by norm_num)).trans (hc e e' m hm hce hpe hce' hpe' hl)

#print axioms cross_of_quotes

end Uniform2754.PriceBridge
