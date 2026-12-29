import Uniform2752InteriorBandTargets

/-! Read one change index from the rational block accumulator.
Repeated insertions append flag vectors to its first matching row. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
set_option autoImplicit false

def carried (Z : QChanges) (d : ℕ) :=
  ((Z.find? (fun p => p.1 == d)).map Prod.snd).getD []

private theorem carry_map (Z : QChanges) (d e f : ℕ) (v : QVec)
    (found : e = d → (Z.find? (fun p => p.1 == d)).isSome) :
    carried (Z.map fun p => if p.1 == d then (p.1,p.2 ++ [(f,v)]) else p) e =
      carried Z e ++ (if e = d then [(f,v)] else []) := by
  induction Z with
  | nil =>
    have ne : e ≠ d := by simpa using found
    simp [carried,ne]
  | cons p Z ih =>
    by_cases he : p.1 = e
    · subst e
      by_cases hd : p.1 = d <;> simp [carried,hd]
    have h : e = d → (Z.find? (fun p => p.1 == d)).isSome := by
      intro eq
      subst d
      simpa [List.find?_cons,he] using found rfl
    by_cases hd : p.1 = d
    · subst d
      simpa [carried,List.find?_cons,he] using ih h
    simpa [carried,List.find?_cons,he,hd] using ih h

theorem carried_add (Z : QChanges) (d e f : ℕ) (v : QVec) :
    carried (qaddChange Z d f v) e = carried Z e ++ (if e = d then [(f,v)] else []) := by
  rw [qaddChange]
  split
  · rename_i h
    exact carry_map Z d e f v (by simp [h])
  rename_i h
  by_cases eq : e = d
  · subst e
    simp [carried,List.find?_append,h]
  simp [carried,List.find?_append,eq,Ne.symm eq]

#print axioms carried_add
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
