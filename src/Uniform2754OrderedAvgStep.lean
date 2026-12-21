import Uniform2754OrderedShortClass
import Alias29ContactsDrawAll
import Alias29ContactsStrip
import Alias29HeavySum
import Mathlib.Algebra.Order.Field.Rat
/-!
UNTESTED (not built by the author).

Piece (36): the `avg` step of the ordered bound.

`OrderedShortClass.bound_of_short` asks, for a menu cell, `cellWeight * (unitCap * avg (fun y => sum_g roleQuote ..)) <= P`.
The review price does not depend on the ticket `y`, so a bound uniform in `y` is the natural input:

* `weighted_avg_le`: `0 <= w`, `0 <= U` and `f a <= R` for all `a` give `w * (U * avg f) <= w * (U * R)`
  (`avgMono`, `avgConst`);
* `bound_of_short_uniform`: `bound_of_short` with the quote hypothesis replaced by
  `sum_g roleQuote k y j (e + 1) hi g <= R` for every ticket `y`, and `cellWeight * (unitCap * R) <= P`.

`avg`, `avgMono`, `avgConst` live in `Short2755.Primary.RootGame.Alias29.Reentry`, `capPos` in `...Alias29.Load`.

Consumer: the quote side of `OrderedShortClass.bound_of_short`, with `R` the review price (`shapesSum`, via `OrderedSumLift`).

No `sorry`.
-/
namespace Uniform2754.OrderedUnion
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem weighted_avg_le {A : Type} [Fintype A] [Nonempty A] {w U R : ℚ} (hw : 0 ≤ w) (hU : 0 ≤ U)
    (f : A → ℚ) (hf : ∀ a, f a ≤ R) : w * (U * avg f) ≤ w * (U * R) := by
  have h1 : avg f ≤ avg (fun _ : A => R) := avgMono hf
  have h2 : avg (fun _ : A => R) = R := avgConst R
  rw [h2] at h1
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hU) hw

theorem bound_of_short_uniform (k : Fin 3) (e j : ℕ) (m : Fin 9) {q : ℕ} {P R : ℚ}
    (h : Uniform2754.OrderedMenu.orderedMenu (j + 1) (m.val + 3) q)
    (hy : ∀ hi : j < 44, ∀ y : _root_.Alias29.Digest.Ticket,
      ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j (e + 1) hi g ≤ R)
    (hR : Link.cellWeight k e j * (Short2755.Primary.RootGame.Alias29.Load.unitCap k * R) ≤ P) :
    Link.cellWeight k e j * Link.physCost k (e + 1) j m ≤ P := by
  refine bound_of_short k e j m h (fun hi => ?_)
  exact (weighted_avg_le (cellWeight_nonneg k e j)
    (Short2755.Primary.RootGame.Alias29.Load.capPos k) _ (hy hi)).trans hR

#print axioms weighted_avg_le
#print axioms bound_of_short_uniform

end Uniform2754.OrderedUnion
