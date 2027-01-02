import Alias29PinAllBank
import FastEndSparse9_2752
import Mathlib.Tactic.Eval

/-! Core builder and boolean validator for Cut 2 (FastEnd book8 / book029).
See docs/reduction/LateDirectDecouple2752.md §2.2. -/
namespace Alias29.FastEnd

private def bookToExpr : Book → Lean.Expr
  | .line k j d z v =>
    Lean.mkAppN (.const ``Book.line [])
      #[Lean.mkRawNatLit k, Lean.mkRawNatLit j, Lean.mkRawNatLit d,
        Lean.mkRawNatLit z, Lean.mkRawNatLit v]
  | .fork cut l r =>
    Lean.mkAppN (.const ``Book.fork [])
      #[Lean.mkRawNatLit cut, bookToExpr l, bookToExpr r]

instance : Lean.ToExpr Book where
  toExpr := bookToExpr
  toTypeExpr := .const ``Book []

def bookKey (k j d : Nat) : Nat := (k * 29 + j) * 5 + d

def makeLine (k j d : Nat) : Book :=
  let z := (fastEvaluate9 k j d 1 + 1).toNat
  .line k j d z (fastEvaluate9 k j d z).toNat

def buildFromList : List (Nat × Book) → Book
  | [] => .line 0 0 0 0 0
  | [(_, b)] => b
  | a :: b :: rest =>
    let xs := a :: b :: rest
    let mid := xs.length / 2
    let l := xs.take mid
    let r := xs.drop mid
    let cut := match r with
      | (k, _) :: _ => k
      | [] => 0
    .fork cut (buildFromList l) (buildFromList r)
termination_by xs => xs.length
decreasing_by
  · simp only [l, mid, xs, List.length_take, List.length_cons]; omega
  · simp only [r, mid, xs, List.length_drop, List.length_cons]; omega

def rowEntries (k : Nat) : List (Nat × Book) :=
  let maxJ := min 28 (29 - k)
  (List.range (maxJ + 1)).flatMap fun j =>
    (List.range 5).map fun d => (bookKey k j d, makeLine k j d)

def buildRows (ks : List Nat) : Book :=
  buildFromList (ks.flatMap rowEntries)

def build029 : Book :=
  buildFromList ((List.range 5).map fun d => (bookKey 0 29 d, makeLine 0 29 d))

def Book.validB : Book → Bool
  | .line k j d z v =>
    decide (fastEvaluate9 k j d 1 + 1 = (z : Int)) &&
    decide (fastEvaluate9 k j d z = (v : Int))
  | .fork _ l r => l.validB && r.validB

set_option maxRecDepth 20000 in
theorem Book.valid_of_validB (b : Book) (h : b.validB = true) : b.valid := by
  induction b with
  | line k j d z v =>
    simp only [Book.validB, Book.valid, Bool.and_eq_true, decide_eq_true_eq,
      evaluate_eq_fastEvaluate9] at h ⊢
    exact h
  | fork _ l r ihl ihr =>
    simp only [Book.validB, Book.valid, Bool.and_eq_true] at h ⊢
    exact ⟨ihl h.1, ihr h.2⟩

#print axioms Book.valid_of_validB
end Alias29.FastEnd
