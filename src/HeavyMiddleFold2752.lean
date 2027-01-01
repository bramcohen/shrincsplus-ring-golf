import Mathlib

/-! RetainedContact2752 §9. The two coordinates distinguish whether
the unique front modification is before or after the current cut. -/
namespace Uniform2752.Heavy.Middle
open Finset
set_option autoImplicit false
noncomputable section

variable {I : Type} [Fintype I]
abbrev Vec (α : Type) := α → ℚ

structure Block (α : Type) where
  plain : α → α → ℚ
  change : α → α → ℚ

def left (v : Vec I) (X : I → I → ℚ) : Vec I := fun j => ∑ i, v i * X i j
def right (X : I → I → ℚ) (g : Vec I) : Vec I := fun i => ∑ j, X i j * g j
def dot (v g : Vec I) : ℚ := ∑ i, v i * g i

def push (s : Vec I × Vec I) (b : Block I) :=
  (left s.1 b.plain, left s.2 b.plain + left s.1 b.change)

def pull (b : Block I) (t : Vec I × Vec I) :=
  (right b.plain t.1, right b.plain t.2 + right b.change t.1)

def pair (s t : Vec I × Vec I) := dot s.1 t.2 + dot s.2 t.1

theorem adjoint (v g : Vec I) (X : I → I → ℚ) :
    dot (left v X) g = dot v (right X g) := by
  unfold dot left right
  simp only [sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem step (s t : Vec I × Vec I) (b : Block I) :
    pair (push s b) t = pair s (pull b t) := by
  have l (x y z : Vec I) : dot (x+y) z = dot x z + dot y z := by
    simp [dot,add_mul,sum_add_distrib]
  have r (x y z : Vec I) : dot x (y+z) = dot x y + dot x z := by
    simp [dot,mul_add,sum_add_distrib]
  simp only [pair,push,pull,l,r,adjoint]
  ring

theorem fold (bs : List (Block I)) (s t : Vec I × Vec I) :
    pair (bs.foldl push s) t = pair s (bs.foldr pull t) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => exact (ih (push s b)).trans (step _ _ _)

theorem guard_value (bs : List (Block I)) (v g : Vec I) (normal : ℚ) :
    dot (bs.foldl push (v,fun i => normal * v i)).2 g =
      dot v (bs.foldr pull (g,0)).2 + normal * dot v (bs.foldr pull (g,0)).1 := by
  have eq := fold bs (v,fun i => normal * v i) (g,0)
  simpa [pair,dot,mul_sum,mul_assoc] using eq

/-- A refinement changes only a bracket. The inner side is rounded down. -/
theorem bracket {outer inner up down : ℚ} (ho : outer ≤ up) (hi : down ≤ inner) :
    outer - inner ≤ up - down := sub_le_sub ho hi

#print axioms adjoint
#print axioms step
#print axioms fold
#print axioms guard_value
#print axioms bracket
end
end Uniform2752.Heavy.Middle
