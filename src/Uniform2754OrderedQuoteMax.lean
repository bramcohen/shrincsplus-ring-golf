import Uniform2754OrderedAvgStep
/-!
UNTESTED (not built by the author).

Piece (45): the ticket-uniform ceiling `R` of `OrderedAvgStep.bound_of_short_uniform` is the maximum over tickets, so its
quote hypothesis `hy` is free.

* `ticketMax f`: the maximum of `f : ι → ℚ` over a finite nonempty index type;
* `le_ticketMax`: `f y <= ticketMax f`;
* `bound_of_short_max`: on a menu cell, `cellWeight * physCost <= P` from the single price inequality
  `cellWeight * (unitCap * ticketMax (fun y => sum over templates of roleQuote k y j (e + 1) hi g)) <= P`, for `j < 44`.

So the data of the ordered `bound` is one inequality per menu cell (the quote of the WORST ticket against the price),
with no existential ceiling to choose.

No `sorry`.
-/
namespace Uniform2754.OrderedUnion
open Finset
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

/-- The maximum of `f` over a finite nonempty index type. -/
noncomputable def ticketMax {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℚ) : ℚ :=
  Finset.univ.sup' Finset.univ_nonempty f

theorem le_ticketMax {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℚ) (y : ι) : f y ≤ ticketMax f :=
  Finset.le_sup' f (Finset.mem_univ y)

theorem bound_of_short_max [Nonempty _root_.Alias29.Digest.Ticket] (k : Fin 3) (e j : ℕ) (m : Fin 9) {q : ℕ} {P : ℚ}
    (hj : j < 44)
    (h : Uniform2754.OrderedMenu.orderedMenu (j + 1) (m.val + 3) q)
    (hR : Link.cellWeight k e j * (Short2755.Primary.RootGame.Alias29.Load.unitCap k *
      ticketMax (fun y : _root_.Alias29.Digest.Ticket =>
        ∑ g ∈ templates (min 11 (45 - j)) (m.val + 3), roleQuote k y j (e + 1) hj g)) ≤ P) :
    Link.cellWeight k e j * Link.physCost k (e + 1) j m ≤ P :=
  bound_of_short_uniform k e j m h (fun hi y => le_ticketMax _ y) hR

#print axioms le_ticketMax
#print axioms bound_of_short_max

end Uniform2754.OrderedUnion
