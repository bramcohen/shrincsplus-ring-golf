import Uniform2754LightDerivedBank
import Uniform2754LightModePair

/-! UNTESTED. The narrow words of a split `(e, l)` from three pair computations instead of six single ones:
`modeMatrixLow` for the `i = false` tags 0 and 1, `modeMatrixPair` for the `i = false` tags 2 and 3, and
`modeMatrixPair` for the `i = true` tags 2 and 3 (all with `seen = true`). `pairedSlot` reads them in the slot
layout of `slotValue`; `pairedSlot_eq` shows it equals `slotValue` on narrow splits, and `pairedBank`, which
falls back to `derivedBank` on broad splits, equals `derivedBank` (`pairedBank_eq`), so `pairedBank_split` holds.
No `sorry`. -/
namespace Uniform2754.LightMatrixBank
open Uniform2754.LightMode

def pairedSlot (u b e l : Nat) (h : Bool) (r : Nat) : Nat :=
  let lo := modeMatrixLow u b e l (2^512) (2^14848) (28-e-l) false true h
  let pf := modeMatrixPair u b e l (2^512) (2^14848) (28-e-l) false true h
  let pt := modeMatrixPair u b e l (2^512) (2^14848) (28-e-l) true true h
  if r = 0 then lo.1 else if r = 1 then lo.2 else if r = 2 then pf.1 else if r = 3 then pf.2
  else if r = 4 then pt.1 else pt.2

theorem pairedSlot_eq (u b e l : Nat) (hn : e+l ≤ 5) (h : Bool) (r : Nat) :
    pairedSlot u b e l h r = slotValue u b e l h r := by
  unfold pairedSlot slotValue
  split_ifs <;> simp only [value, if_pos hn] <;> rfl

def pairedBank (u b : Nat) : Bank := fun e l j =>
  if e+l ≤ 5 then pairedSlot u b e l (decide (6 ≤ j)) (j % 6) else derivedBank u b e l j

theorem pairedBank_eq (u b : Nat) : pairedBank u b = derivedBank u b := by
  funext e l j
  unfold pairedBank
  split
  · rename_i hn
    rw [pairedSlot_eq u b e l hn]
    rfl
  · rfl

theorem pairedBank_split (u b e l : Nat) : splitCheck (pairedBank u b) u b e l = true := by
  rw [pairedBank_eq]
  exact derived_split u b e l

#print axioms pairedSlot_eq
#print axioms pairedBank_eq
#print axioms pairedBank_split
end Uniform2754.LightMatrixBank
