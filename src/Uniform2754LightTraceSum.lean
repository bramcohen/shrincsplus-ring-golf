import Uniform2754LightInitialDigit
import Uniform2754LightClipCheck

/-! UNTESTED. Stage one uses two initial counts per column at most.
Later stages use the clipped suffix through the same trace interface. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

def initialCell (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x : Nat) :=
  let root := fun a => d.ordinary 1 x 0 0 a 0 0
  retainedSum q k x fun y a c =>
    splitPass (fixedRate i 1) (fixedRadix16 1) q k x y a c (d.menu 1)
      (initialDigit q k x root (d.wild 1) (d.counts 1 x) y a c) (d.lanes 1)

theorem initialCell_eq {z : Setup} (r : TraceRows z) (q : Nat) (i : Fin 3) (k : Nat)
    (d : StripInputs) (h : d.ordinary = r.ordinary k) (x : Nat) :
    initialCell q i k d x = stripCell q i k d 1 x := by
  have e : d.ordinary 1 x = z.state 0 k x := by
    rw [h]
    exact r.ordinary_eq k 1 x
  simp only [initialCell, stripCell, e, if_neg (by decide : (1:Nat) ≠ 7),
    splitPrefix, pooled_initial]

def traceSum (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) :=
  if b = 1 then sumTo (initialCell q i k d) (q+1-k)
  else clippedSum q i k d b

theorem traceSum_eq {z : Setup} (r : TraceRows z) (q : Nat) (i : Fin 3) (k : Nat)
    (d : StripInputs) (h : d.ordinary = r.ordinary k) (b : Nat) :
    traceSum q i k d b = stripSum q i k d b := by
  by_cases hb : b = 1
  · subst b
    have e : initialCell q i k d = stripCell q i k d 1 :=
      funext (initialCell_eq r q i k d h)
    simp only [traceSum, if_pos rfl, e, stripSum]
  · rw [traceSum, if_neg hb]
    apply clippedSum_eq
    intro lo x hx
    rw [h, TraceRows.ordinary, if_pos (And.intro lo hx)]

#print axioms traceSum_eq
end Uniform2754.LightNumericBill
