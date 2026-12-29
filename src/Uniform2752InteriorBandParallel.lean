import Uniform2752InteriorBandResponse

/-! Aggregate transition witnesses by next row, admission and
response. Parallel old and new transitions may have identical rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
set_option autoImplicit false
noncomputable section

open Finset
open scoped Classical

variable {X J : Type} [Fintype X] [Fintype J]

structure Step (X J : Type) where
  row : X → J
  marked : X → Bool
  side : X → Bool
  w : X → ℚ

namespace Step
variable (p : Step X J)

def cost (j : J) (m b : Bool) : ℚ :=
  ∑ x with p.row x = j ∧ p.marked x = m ∧ p.side x = b, p.w x

def pair (j : J) (m : Bool) : Pair := ⟨p.cost j m false,p.cost j m true⟩

theorem group (f : J → Bool → Bool → ℚ) :
    ∑ x, p.w x * f (p.row x) (p.marked x) (p.side x) =
      ∑ j, ∑ m, ∑ b, p.cost j m b * f j m b := by
  let key (x : X) := (p.row x,p.marked x,p.side x)
  rw [← sum_fiberwise_of_maps_to (fun x _ => mem_univ (key x)),Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => sum_congr rfl fun b _ => ?_
  simp only [key,Prod.mk.injEq,cost,sum_mul]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨e,g,h⟩ := (mem_filter.mp hx).2
  rw [e,g,h]

theorem response (V E : J → Bool → ℚ) (V0 : ∀ j b, 0 ≤ V j b) (E0 : ∀ j b, 0 ≤ E j b)
    (a : J → Bool → Allowance) (fit : ∀ j m, Fits (p.pair j m) (a j m)) :
    (∑ x, p.w x * V (p.row x) (p.side x)) ≤
      ∑ j, ((a j false).eval (V j false) (V j true) + (a j true).eval (V j false) (V j true)) ∧
    (∑ x, p.w x * (if p.marked x then V (p.row x) (p.side x) else E (p.row x) (p.side x))) ≤
      ∑ j, ((a j false).eval (E j false) (E j true) + (a j true).eval (V j false) (V j true)) := by
  have le (j : J) := advance (fit j false) (fit j true)
    (V0 j false) (V0 j true) (E0 j false) (E0 j true)
  constructor
  · rw [p.group (fun j _ b => V j b)]
    refine sum_le_sum fun j _ => ?_
    simpa only [Fintype.sum_bool,pair,Pair.eval,add_comm,add_left_comm,add_assoc] using (le j).1
  rw [p.group (fun j m b => if m then V j b else E j b)]
  refine sum_le_sum fun j _ => ?_
  simpa only [Fintype.sum_bool,pair,Pair.eval,Bool.false_eq_true,if_false,if_true,
    add_comm,add_left_comm,add_assoc] using (le j).2

#print axioms response
end Step
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
