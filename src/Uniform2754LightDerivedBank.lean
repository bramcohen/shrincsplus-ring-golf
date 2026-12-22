import Uniform2754LightMatrixChecks

/-! UNTESTED. A matrix bank computed from the narrow and broad matrices, so that no literal table is needed.
Slot `j` of the split `(e, l)` reads block `j / 6` (the output side) and position `j % 6`: positions 0 to 3
are the `i = false` tags and positions 4 and 5 are the `i = true` tags 2 and 3, exactly the layout of `index`.
`derived_six` shows `six` holds for `derivedBank` on every side and `derived_split` gives `splitCheck`.
No `sorry`. -/
namespace Uniform2754.LightMatrixBank

def slotValue (u b e l : Nat) (h : Bool) (r : Nat) : Nat :=
  if r = 0 then value u b e l false h 0
  else if r = 1 then value u b e l false h 1
  else if r = 2 then value u b e l false h 2
  else if r = 3 then value u b e l false h 3
  else if r = 4 then value u b e l true h 2
  else value u b e l true h 3

def derivedBank (u b : Nat) : Bank := fun e l j => slotValue u b e l (decide (6 ≤ j)) (j % 6)

theorem derived_six (u b e l : Nat) (h : Bool) : six (derivedBank u b) u b e l h = true := by
  have f2 : ((2 : Fin 4) : Nat) = 2 := rfl
  have f3 : ((3 : Fin 4) : Nat) = 3 := rfl
  cases h <;> simp [six, derivedBank, slotValue, index, f2, f3]

theorem derived_split (u b e l : Nat) : splitCheck (derivedBank u b) u b e l = true := by
  simp [splitCheck, derived_six]

#print axioms derived_six
#print axioms derived_split
end Uniform2754.LightMatrixBank
