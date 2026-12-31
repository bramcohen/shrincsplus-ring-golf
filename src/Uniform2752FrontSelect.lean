import Uniform2752RetainedSelectionCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
set_option autoImplicit false

abbrev Exponents := List ℕ
abbrev Entries := List (ℕ × Exponents)
abbrev Indexed := List (ℕ × ℕ)
abbrev RawTab := List (List ℕ × Entries)
abbrev IndexTab := List (List ℕ × Indexed)

def decodeCol (D : Array Exponents) (L : Indexed) : Entries :=
  L.map fun p => (p.1,D[p.2]?.getD [])
def decodeTab (D : Array Exponents) (T : IndexTab) : RawTab :=
  T.map fun p => (p.1,decodeCol D p.2)
def indexCol (V : Array ℕ) (L : Indexed) :=
  (L.map fun p => p.1 * V[p.2]?.getD 1).sum

theorem index_eq (Y : Fin 8 → ℕ) (D : Array Exponents) (L : Indexed) :
    indexCol (D.map (mono Y)) L = colN Y (decodeCol D L) := by
  unfold indexCol colN decodeCol
  rw [List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, Array.getElem?_map]
  cases h : D[x.2]? with
  | none => simp [mono, prod8]
  | some ex => rfl

#print axioms index_eq

def shortTab (V : Array ℕ) (T : IndexTab) (e j : ℕ) (b : Bool) (s : ℕ) :=
  decide (dated e j b s * 2^97 ≤ (price e j b).price s * donor e j b s 0) &&
  decide (dated e j b (s+1) * 2^97 ≤ (price e j b).price s * donor e j b s 1) &&
  T.all fun p =>
    if p.1.sum = 0 then
      decide ((dated e j b s + dated e j b (s+1)) * 2^128 + indexCol V p.2 ≤
        (price e j b).price s * 2^56)
    else p.2.isEmpty ||
      decide (indexCol V p.2 * 2^(88 + 25 * p.1.sum) ≤
        (price e j b).price s * marks e j b s p.1 * 2^144)

theorem short_eq (D : Array Exponents) (T : IndexTab) (e j : ℕ) (b : Bool) (s : ℕ) :
    shortTab (D.map (mono (askY e j b s))) T e j b s =
      rowTab (decodeTab D T) e j b s := by
  unfold shortTab rowTab decodeTab
  rw [List.all_map]
  refine congrArg (Bool.and _) ?_
  apply congrArg (fun f => T.all f)
  funext p
  simp only [Function.comp_apply, index_eq]
  by_cases hz : p.1.sum = 0
  · simp only [hz, if_true]
  · cases hp : p.2 with
    | nil => simp [hz, colN, decodeCol]
    | cons x xs => simp [hz]

#print axioms short_eq

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck
