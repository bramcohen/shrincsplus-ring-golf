import Uniform2754OrderedAvgStep
/-!
UNTESTED (not built by the author).

Piece (45): the ticket-uniform ceiling `R` of `OrderedAvgStep.bound_of_short_uniform` is the quote of a worst ticket.

* `bound_of_short_max`: on a menu cell, `cellWeight * physCost <= P` from a WORST ticket `y0` (the quote of every ticket is
  at most the quote of `y0`) and the single price inequality `cellWeight * (unitCap * quote y0) <= P`, for `j < 44`.
  The maximizing ticket is data, not a `Fintype` search: the ticket type is large and its instance search hit the
  maximum recursion depth.

So the data of the ordered `bound` is one inequality per menu cell (the quote of the WORST ticket against the price),
with no existential ceiling to choose.

No `sorry`.
-/
namespace Uniform2754.OrderedUnion
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

theorem bound_of_short_max (k : Fin 3) (e j : ℕ) (m : Fin 9) {q : ℕ} {P : ℚ}
    (hj : j < 44)
    (h : Uniform2754.OrderedMenu.orderedMenu (j + 1) (m.val + 3) q)
    (y0 : _root_.Alias29.Digest.Ticket)
    (hy0 : ∀ y : _root_.Alias29.Digest.Ticket,
      ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j (e + 1) hj g ≤
        ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y0 j (e + 1) hj g)
    (hR : Link.cellWeight k e j * (Short2755.Primary.RootGame.Alias29.Load.unitCap k *
      ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y0 j (e + 1) hj g) ≤ P) :
    Link.cellWeight k e j * Link.physCost k (e + 1) j m ≤ P :=
  bound_of_short_uniform k e j m h (fun hi y => hy0 y) hR

#print axioms bound_of_short_max

end Uniform2754.OrderedUnion
