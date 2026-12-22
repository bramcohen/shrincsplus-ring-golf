import Uniform2754LightTraceSum

/-! UNTESTED. A public view of `initialCell`: its defining right hand side expanded through the private helpers `headAndTail`, `firstPart` and
`laterPart` of `TraceSum`, as public copies with the same bodies. The equality with `initialCell` is `rfl`, which shows the helpers are
definitionally the copies; the field-level agreement lemma then needs no edit of that module. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

/-- UNTESTED. Public copy of the private `headAndTail`. -/
def viewHeadTail (r : Nat) (f g : Nat → Nat) (n : Nat) :=
  if n = 0 then 0 else f 0 +
    (if r = 0 then 0 else r * sumTo (fun j => g (j+1)) (n-1))

/-- UNTESTED. Public copy of the private `firstPart`. -/
def viewFirst (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x y : Nat) :=
  let root := fun a => d.ordinary 1 x 0 0 a 0 0
  sumTo (fun a => sumTo (fun c =>
    splitPass (fixedRate i 1) (fixedRadix16 1) q k x y a c (d.menu 1)
      (initialDigit q k x root (d.wild 1) (d.counts 1 x) y a c) (d.lanes 1))
    (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2)

/-- UNTESTED. Public copy of the private `laterPart`. -/
def viewLater (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x y : Nat) :=
  sumTo (fun a => sumTo (fun c =>
    splitPass (fixedRate i 1) (fixedRadix16 1) q k x y a c (d.menu 1)
      (bareDigit q k x (d.counts 1 x) y c) (d.lanes 1))
    (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2)

/-- UNTESTED. The public expression of `initialCell`. -/
def initialCellView (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x : Nat) :=
  viewHeadTail (d.wild 1) (viewFirst q i k d x) (viewLater q i k d x) (q+1-k-x)

/-- UNTESTED. `initialCell` is its public view, by `rfl`. -/
theorem initialCell_view (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x : Nat) :
    initialCell q i k d x = initialCellView q i k d x := rfl

/-- UNTESTED. Inputs agreeing on the stage one fields that `initialCell` reads, the root slice, the wild count, the counts at `x`, the menu and the
lanes, have the same `initialCell`. -/
theorem initialCell_fields_eq (q : Nat) (i : Fin 3) (k : Nat) (d d' : StripInputs) (x : Nat)
    (hr : ∀ a, d.ordinary 1 x 0 0 a 0 0 = d'.ordinary 1 x 0 0 a 0 0) (hw : d.wild 1 = d'.wild 1)
    (hc : d.counts 1 x = d'.counts 1 x) (hm : d.menu 1 = d'.menu 1) (hl : d.lanes 1 = d'.lanes 1) :
    initialCell q i k d x = initialCell q i k d' x := by
  have hroot : (fun a => d.ordinary 1 x 0 0 a 0 0) = (fun a => d'.ordinary 1 x 0 0 a 0 0) := funext hr
  rw [initialCell_view, initialCell_view]
  simp only [initialCellView, viewHeadTail, viewFirst, viewLater, hroot, hw, hc, hm, hl]

#print axioms initialCell_view
#print axioms initialCell_fields_eq

end Uniform2754.LightNumericBill
