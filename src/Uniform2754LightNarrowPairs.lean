import Uniform2754LightModeQuote
import Uniform2754LightMatrixChecks

/-! UNTESTED. Narrow tag pairs for the six-slot bank check, in the pattern of the broad pairs.
`narrowLowPair` gives tags 0 and 1 of the `i = false` matrix from the single empty-flag quote (one shared
true coefficient), `narrowTwo` and `narrowThree` give tags 2 and 3 for either first flag as one sum over the
masks with `i || a || c || r`. `sixNarrow` tests the six bank slots with them and `six_of_narrow` recovers
`LightMatrixBank.six` on the narrow side `e + l <= 5`. No `sorry`. -/
namespace Uniform2754.LightMode
open Alias29.PairLite

def narrowMask (x a c r : Bool) : Mask :=
  fun j => if j.val=0 then x else if j.val=1 then a else if j.val=2 then c else r

def narrowGather (u b e l R T L : Nat) (i a c r h v : Bool) : Nat :=
  gathered u b (fun x => if x then l else e) v R T L (narrowMask i a c r) (narrowMask a c r h)

def narrowLowPair (u b e l R T L : Nat) (h : Bool) : Nat × Nat :=
  let g := narrowGather u b e l R T L false false false false h
  (8 * g true, 4 * (g false - g true))

def narrowTwoTerm (u b e l R T L : Nat) (i h a c r : Bool) : Nat :=
  if i || a || c || r then
    narrowGather u b e l R T L i a c r h false - narrowGather u b e l R T L i a c r h true
  else 0

def narrowThreeTerm (u b e l R T L : Nat) (i h a c r : Bool) : Nat :=
  if i || a || c || r then 2 * narrowGather u b e l R T L i a c r h true else 0

def narrowSum (F : Bool → Bool → Bool → Nat) : Nat :=
  F true true true + F true true false + (F true false true + F true false false) +
    (F false true true + F false true false + (F false false true + F false false false))

def narrowTwo (u b e l R T L : Nat) (i h : Bool) : Nat :=
  narrowSum (narrowTwoTerm u b e l R T L i h)

def narrowThree (u b e l R T L : Nat) (i h : Bool) : Nat :=
  narrowSum (narrowThreeTerm u b e l R T L i h)

theorem narrowLowPair_eq (u b e l R T L : Nat) (h : Bool) :
    narrowLowPair u b e l R T L h =
      (modeMatrixN u b e l R T L false true h 0, modeMatrixN u b e l R T L false true h 1) := by
  rw [modeMatrixN_low u b e l R T L true h 0 (by decide),
    modeMatrixN_low u b e l R T L true h 1 (by decide)]
  unfold narrowLowPair narrowGather narrowMask modeQuoteN
  simp

theorem narrowTwo_eq (u b e l R T L : Nat) (i h : Bool) :
    modeMatrixN u b e l R T L i true h 2 = narrowTwo u b e l R T L i h := by
  unfold modeMatrixN modeQuoteN narrowTwo narrowSum narrowTwoTerm narrowGather narrowMask
  simp

theorem narrowThree_eq (u b e l R T L : Nat) (i h : Bool) :
    modeMatrixN u b e l R T L i true h 3 = narrowThree u b e l R T L i h := by
  unfold modeMatrixN modeQuoteN narrowThree narrowSum narrowThreeTerm narrowGather narrowMask
  simp

#print axioms narrowLowPair_eq
#print axioms narrowTwo_eq
#print axioms narrowThree_eq
end Uniform2754.LightMode

namespace Uniform2754.LightMatrixBank
open Uniform2754.LightMode

def sixNarrow (M : Bank) (u b e l : Nat) (h : Bool) : Bool :=
  let lo := narrowLowPair u b e l (2^512) (2^14848) (28-e-l) h
  let test := fun i t (v : Nat) => M e l (index i h t) == v
  test false 0 lo.1 && test false 1 lo.2 &&
    test false 2 (narrowTwo u b e l (2^512) (2^14848) (28-e-l) false h) &&
    test false 3 (narrowThree u b e l (2^512) (2^14848) (28-e-l) false h) &&
    test true 2 (narrowTwo u b e l (2^512) (2^14848) (28-e-l) true h) &&
    test true 3 (narrowThree u b e l (2^512) (2^14848) (28-e-l) true h)

theorem six_of_narrow (M : Bank) (u b e l : Nat) (h : Bool) (small : e+l ≤ 5)
    (ok : sixNarrow M u b e l h = true) : six M u b e l h = true := by
  have lo := narrowLowPair_eq u b e l (2^512) (2^14848) (28-e-l) h
  have e0 : value u b e l false h 0 =
      (narrowLowPair u b e l (2^512) (2^14848) (28-e-l) h).1 := by
    unfold value; rw [if_pos small, lo]; rfl
  have e1 : value u b e l false h 1 =
      (narrowLowPair u b e l (2^512) (2^14848) (28-e-l) h).2 := by
    unfold value; rw [if_pos small, lo]; rfl
  have e2 : value u b e l false h 2 = narrowTwo u b e l (2^512) (2^14848) (28-e-l) false h := by
    unfold value; rw [if_pos small]; exact narrowTwo_eq _ _ _ _ _ _ _ _ _
  have e3 : value u b e l false h 3 = narrowThree u b e l (2^512) (2^14848) (28-e-l) false h := by
    unfold value; rw [if_pos small]; exact narrowThree_eq _ _ _ _ _ _ _ _ _
  have e4 : value u b e l true h 2 = narrowTwo u b e l (2^512) (2^14848) (28-e-l) true h := by
    unfold value; rw [if_pos small]; exact narrowTwo_eq _ _ _ _ _ _ _ _ _
  have e5 : value u b e l true h 3 = narrowThree u b e l (2^512) (2^14848) (28-e-l) true h := by
    unfold value; rw [if_pos small]; exact narrowThree_eq _ _ _ _ _ _ _ _ _
  simp only [sixNarrow] at ok
  simp only [six, e0, e1, e2, e3, e4, e5]
  exact ok

#print axioms six_of_narrow
end Uniform2754.LightMatrixBank
