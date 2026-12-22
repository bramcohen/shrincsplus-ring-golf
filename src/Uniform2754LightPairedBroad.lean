import Uniform2754LightPairedBank
import Uniform2754LightBroadPair

/-! UNTESTED. The broad words of a split `(e, l)` with `6 <= e + l` from three broad pair evaluations, in the
slot layout of `slotValue`. `broadSlot` reads `broadMatrixLow` (`i = false`, tags 0 and 1), `broadMatrixPair`
(`i = false`, tags 2 and 3) and `broadMatrixPair` (`i = true`, tags 2 and 3); `broadSlot_eq` shows it equals
`slotValue` on broad splits, and `fullBank` uses `pairedSlot` on narrow and `broadSlot` on broad splits and
equals `derivedBank` (`fullBank_eq`), hence `fullBank_split`. No `sorry`. -/
namespace Uniform2754.LightMatrixBank
open Uniform2754.LightMode

def broadSlot (u b e l : Nat) (h : Bool) (r : Nat) : Nat :=
  let lo := broadMatrixLow u b e l (2^768) (2^22272) (28-e-l) false true h
  let pf := broadMatrixPair u b e l (2^768) (2^22272) (28-e-l) false true h
  let pt := broadMatrixPair u b e l (2^768) (2^22272) (28-e-l) true true h
  if r = 0 then lo.1 else if r = 1 then lo.2 else if r = 2 then pf.1 else if r = 3 then pf.2
  else if r = 4 then pt.1 else pt.2

theorem broadSlot_eq (u b e l : Nat) (hn : ¬ e+l ≤ 5) (h : Bool) (r : Nat) :
    broadSlot u b e l h r = slotValue u b e l h r := by
  unfold broadSlot slotValue
  dsimp only
  by_cases h0 : r = 0
  · simp only [if_pos h0, value, if_neg hn] <;> rfl
  by_cases h1 : r = 1
  · simp only [if_neg h0, if_pos h1, value, if_neg hn] <;> rfl
  by_cases h2 : r = 2
  · simp only [if_neg h0, if_neg h1, if_pos h2, value, if_neg hn] <;> rfl
  by_cases h3 : r = 3
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_pos h3, value, if_neg hn] <;> rfl
  by_cases h4 : r = 4
  · simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, value, if_neg hn] <;> rfl
  simp only [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, value, if_neg hn] <;> rfl

def fullBank (u b : Nat) : Bank := fun e l j =>
  if e+l ≤ 5 then pairedSlot u b e l (decide (6 ≤ j)) (j % 6)
  else broadSlot u b e l (decide (6 ≤ j)) (j % 6)

theorem fullBank_eq (u b : Nat) : fullBank u b = derivedBank u b := by
  funext e l j
  unfold fullBank
  split
  · rename_i hn
    rw [pairedSlot_eq u b e l hn]
    rfl
  · rename_i hn
    rw [broadSlot_eq u b e l hn]
    rfl

theorem fullBank_split (u b e l : Nat) : splitCheck (fullBank u b) u b e l = true := by
  rw [fullBank_eq]
  exact derived_split u b e l

#print axioms broadSlot_eq
#print axioms fullBank_eq
#print axioms fullBank_split
end Uniform2754.LightMatrixBank
