import Uniform2754LightRows

/-! UNTESTED. A narrow split stores two blocks of six words. A broad
split needs only the first block. Slots zero through three belong to
the low flag and slots four and five to the surviving high tags. -/
namespace Uniform2754.LightMatrixBank
open Uniform2754.LightRows

abbrev Bank := Nat → Nat → Nat → Nat

def side (e l : Nat) (out : Bool) := if e+l ≤ 5 then out else false

def index (i out : Bool) (t : Fin 4) :=
  (if out then 6 else 0) + (if i then 2+t.val else t.val)

def continuation (M : Bank) (i : Bool) : Words := fun e l h t =>
  if i = true ∧ t.val < 2 then 0 else M e l (index i (side e l h) t)

def ticket (M : Bank) : Words := fun e l h t =>
  if h = false ∧ t.val < 2 then 0 else continuation M false e l h t

theorem index_bound (e l : Nat) (i h : Bool) (t : Fin 4) :
    index i (side e l h) t < (if e+l ≤ 5 then 12 else 6) := by
  unfold index side
  by_cases hn : e+l ≤ 5
  · rw [if_pos hn, if_pos hn]
    cases h <;> cases i <;> simp <;> omega
  · rw [if_neg hn, if_neg hn]
    cases i <;> simp <;> omega

#print axioms index_bound
end Uniform2754.LightMatrixBank
