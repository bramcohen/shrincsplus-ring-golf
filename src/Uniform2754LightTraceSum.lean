import Uniform2754LightInitialDigit
import Uniform2754LightClipCheck

/-! UNTESTED. Stage one uses two initial counts per column at most.
Later stages use the clipped suffix through the same trace interface. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits Uniform2754.LightCountBill
open WarmCore.Intake.Light

private def headAndTail (r : Nat) (f g : Nat → Nat) (n : Nat) :=
  if n = 0 then 0 else f 0 +
    (if r = 0 then 0 else r * sumTo (fun j => g (j+1)) (n-1))

private theorem headAndTail_eq (r : Nat) (f g : Nat → Nat) (n : Nat)
    (rest : ∀ j, f (j+1) = r * g (j+1)) :
    headAndTail r f g n = sumTo f n := by
  have step (m : Nat) :
      sumTo f (m+1) = f 0 + r * sumTo (fun j => g (j+1)) m := by
    induction m with
    | zero => simp [sumTo]
    | succ m ih =>
      rw [sumTo, ih, rest m,
        show sumTo (fun j => g (j+1)) (m+1) =
          sumTo (fun j => g (j+1)) m + g (m+1) by rfl, Nat.mul_add, Nat.add_assoc]
  cases n with
  | zero => rfl
  | succ n =>
    rw [step]
    by_cases z : r = 0 <;> simp [headAndTail, z]

private def firstPart (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x y : Nat) :=
  let root := fun a => d.ordinary 1 x 0 0 a 0 0
  sumTo (fun a => sumTo (fun c =>
    splitPass (fixedRate i 1) (fixedRadix16 1) q k x y a c (d.menu 1)
      (initialDigit q k x root (d.wild 1) (d.counts 1 x) y a c) (d.lanes 1))
    (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2)

private def laterPart (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x y : Nat) :=
  sumTo (fun a => sumTo (fun c =>
    splitPass (fixedRate i 1) (fixedRadix16 1) q k x y a c (d.menu 1)
      (bareDigit q k x (d.counts 1 x) y c) (d.lanes 1))
    (if y == 0 then 1 else 2)) (if x == 0 then 1 else 2)

def initialCell (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (x : Nat) :=
  headAndTail (d.wild 1) (firstPart q i k d x) (laterPart q i k d x) (q+1-k-x)

theorem initialCell_eq {z : Setup} (r : TraceRows z) (q : Nat) (i : Fin 3) (k : Nat)
    (d : StripInputs) (h : d.ordinary = r.ordinary k) (x : Nat) :
    initialCell q i k d x = stripCell q i k d 1 x := by
  have e : d.ordinary 1 x = z.state 0 k x := by
    rw [h]
    exact r.ordinary_eq k 1 x
  have rest (j : Nat) : firstPart q i k d x (j+1) = d.wild 1 * laterPart q i k d x (j+1) := by
    unfold firstPart laterPart
    apply sumScale
    intro a
    apply sumScale
    intro c
    apply splitPass_scale
    intro n l
    by_cases z : d.wild 1 = 0 <;> simp [initialDigit, z]
  rw [initialCell, headAndTail_eq _ _ _ _ rest]
  have digits (y a c : Nat) :
      pooledDigit q k x (z.state 0 k x) (d.wild 1) (d.counts 1 x) y a c =
        initialDigit q k x (fun j => z.state 0 k x 0 0 j 0 0) (d.wild 1) (d.counts 1 x) y a c := by
    funext n l
    exact pooled_initial z q k x _ _ y a c n l
  unfold firstPart
  simp only [stripCell, e, if_neg (by decide : (1:Nat) ≠ 7),
    splitPrefix, digits, retainedSum]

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
    simp only [traceSum, if_true, e, stripSum]
  · rw [traceSum, if_neg hb]
    apply clippedSum_eq
    intro lo x hx
    rw [h, TraceRows.ordinary, if_pos (And.intro lo hx)]

#print axioms traceSum_eq
end Uniform2754.LightNumericBill
