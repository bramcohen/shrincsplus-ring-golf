import Uniform2754IncompleteLaw
import Uniform2754IncompleteSolve
/-!
The slot polynomials of the Incomplete suffix, generated in Lean (judeallred-f1, CH40b).  DRAFT.

The suffix fold of `Uniform2754IncompleteBlockFold` takes, per penalty group, a list of monomials
for every failure mask and name count.  In the source they come from `pack_join_round_suffix.py`
(`slot`, `marks`, `solve`, `early`, `row`), which at each node of a recursion over width classes
picks one of three upper bounds (the full ordered enumeration, the fractional rule, or the
unconditional grant one) by a floating-point score.  The score only selects; it is never used as a
bound.  This file states the same recursion with the score evaluated in exact rationals, so that
the polynomials are a function of the block parameters `(mode, slot, date, load, names, penalty)`
and of the capacity function `capf`, with no table.

Status.  The definitions build.  With the score in exact rationals the Python recursion gives the
same polynomials as the floating-point original at load 28 (same 821,072 monomials and the same
fold output to the printed precision); that comparison is numerical evidence about the Python,
and no theorem here evaluates them.  `#eval` of `slot` on two small outer slots
(slot 4 at date 36, loads 4 and 3, 20 names, penalties 3 and 8) returns the source's coefficients
(the one inexact coefficient is the source's upward rounding of the exact value); again evidence.  The source rounds every product up to a
multiple of `2^-384`; these definitions are exact, hence below the source.  That each of the three
alternatives is a valid upper bound is an input of the argument, not proved here.

Since then `marks` is evaluated by theorem at load 28: `IncompleteSlotMarks28.marks_data` gives it at
every slot root of cuts 28 and 32 (penalties 3, 8, 15) as kernel-checked data, for any capacity
function that agrees with `deep_shapes.cap` where the slots read it, and
`IncompleteMaskData.mask_bnd` (with the twelve modules `Uniform2754IncompleteMaskB{b}P{pen}G{good}`)
bounds `slot` and `maskPoly` at load 28 by kernel-checked tables, as the groups below read them.

The pure definitions (`solve` to `slotsOf`) are in `Uniform2754IncompleteSolve`, same namespace;
this file adds the penalty groups of the fold.

* `solve`: the recursion over width classes (structural on the list of classes).
* `marks`: the demand of one slot, outer (`inner = false`) or inner quarter, and its classes.
* `slot`: outer polynomial, multiplied by the inner one on its generation-zero witness when the
  mode asks for it.
* `maskPoly`: the product over the failed slots of a mask, each slot seeing the names already
  chosen by the higher slots (`tables()` in the fold source).
* `groupOf`, `groups`: the three penalty groups of a cut as `IncompleteBlockFold.Group`s, so that
  `IncompleteLaw.block32 cap (groups capf 32 q cap)` has no parameter left but `capf`.
-/
namespace Uniform2754.IncompleteSlots

open Finset

open IncompleteBlockFold in
/-- The monomials of a polynomial within the capacity left by `a` names. -/
def monsOf (P : SPoly) (cap a : ℕ) : List Mon :=
  (List.range (cap - a + 1)).flatMap fun j => (List.range (j + 1)).flatMap fun l =>
    (List.range (j + 1)).filterMap fun e => if P j l e = 0 then none else some ⟨j, l, e, P j l e⟩

open IncompleteBlockFold in
/-- One penalty group of the cut `b` at load `q`. -/
def groupOf (capf : ℕ → ℕ → ℕ → ℕ) (b q cap lo hi : ℕ) (penalty : ℚ≥0) : Group :=
  ⟨lo, min cap hi, fun good m a =>
    monsOf (maskPoly (fun i p => slot capf penalty good (i + 1) (b + i + 1) q p) (slotsOf m) a) cap a⟩

open IncompleteBlockFold in
/-- The three penalty groups: older-name counts 0..5, 6..12 and 13..29 at penalties 3, 8 and 15. -/
def groups (capf : ℕ → ℕ → ℕ → ℕ) (b q cap : ℕ) : List Group :=
  [groupOf capf b q cap 0 5 3, groupOf capf b q cap 6 12 8, groupOf capf b q cap 13 29 15]

end Uniform2754.IncompleteSlots
