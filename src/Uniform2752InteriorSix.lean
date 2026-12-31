import Uniform2752InteriorBandValue
import Mathlib.Tactic

namespace Uniform2752InteriorBandValue
set_option autoImplicit false

def payMax (a b t l r : Nat) :=
  if l = r then (a+b+t)*l
  else if l < r then a*l+(b+t)*r
  else (a+t)*l+b*r

def advSix (left right : Vec) (row : List Entry) : Nat × Nat :=
  row.foldl (fun acc e =>
    let l := at0 left e.h
    let r := at0 right e.h
    let fresh := payMax e.x e.y e.z l.1 r.1
    (acc.1 + payMax e.a e.b e.t l.1 r.1 + fresh,
     acc.2 + payMax e.a e.b e.t l.2 r.2 + fresh)) (0,0)

theorem payMax_eq (a b t l r : Nat) :
    payMax a b t l r = a*l+b*r+t*max l r := by
  unfold payMax
  by_cases he : l = r
  · subst r
    simp only [if_pos rfl, max_self]
    ring
  rw [if_neg he]
  by_cases h : l < r
  · rw [if_pos h, max_eq_right h.le]
    ring
  · rw [if_neg h, max_eq_left (Nat.le_of_not_gt h)]
    ring

theorem advSix_eq (left right : Vec) (row : List Entry) :
    advSix left right row = advRow left right row := by
  simp only [advSix, advRow, payMax_eq, Nat.add_assoc]

#print axioms payMax_eq
#print axioms advSix_eq

end Uniform2752InteriorBandValue
