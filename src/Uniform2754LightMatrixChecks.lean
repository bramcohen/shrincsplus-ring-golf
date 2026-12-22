import Uniform2754LightMatrixBank
import Uniform2754LightMode
import Uniform2754LightBroad

/-! UNTESTED. The width and block arguments are the canonical class values.
The wide case never evaluates the second output side. -/
namespace Uniform2754.LightMatrixBank
open Uniform2754.LightMode

def value (u b e l : Nat) (i h : Bool) (t : Fin 4) :=
  if e+l ≤ 5 then
    modeMatrixN u b e l (2^512) (2^14848) (28-e-l) i true h t.val
  else
    broadMatrixN u b e l (2^768) (2^22272) (28-e-l) i true h t.val

def six (M : Bank) (u b e l : Nat) (h : Bool) :=
  let test := fun i t => M e l (index i h t) == value u b e l i h t
  test false 0 && test false 1 && test false 2 && test false 3 &&
    test true 2 && test true 3

def splitCheck (M : Bank) (u b e l : Nat) :=
  six M u b e l false && (if e+l ≤ 5 then six M u b e l true else true)

theorem side_checked {M : Bank} {u b e l : Nat} (ok : splitCheck M u b e l = true) (h : Bool) :
    six M u b e l (side e l h) = true := by
  unfold splitCheck at ok
  rw [Bool.and_eq_true] at ok
  have both := ok
  unfold side
  by_cases small : e+l ≤ 5
  · rw [if_pos small]
    cases h
    · exact both.1
    · simpa only [if_pos small] using both.2
  · rw [if_neg small]
    exact both.1

#print axioms side_checked
end Uniform2754.LightMatrixBank
