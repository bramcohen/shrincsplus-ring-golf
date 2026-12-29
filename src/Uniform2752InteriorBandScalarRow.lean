import Uniform2752InteriorBandRow

/-! After summing over the first-date alternatives, turn the two
scalar inequalities into the same row interface as later dates. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {X : Type} [Fintype X]

theorem scalar_row (w : X → ℚ) (m : X → Prop) (v e : X → ℚ) (a b : ℚ)
    (nv : ∀ x, 0 ≤ v x) (ne : ∀ x, 0 ≤ e x)
    (full : ∑ x, w x * v x ≤ a)
    (mark : ∑ x, w x * (if m x then v x else e x) ≤ b) :
    ∃ r : Row X X, r.Check w m v e a b := by
  let r : Row X X := {
    row := id
    side := fun _ => false
    scale := fun _ => 1
    V := fun x _ => v x
    E := fun x _ => e x
    allow := fun x t => ⟨if decide (m x) = t then w x else 0,0,0⟩
    V0 := fun x _ => nv x
    E0 := fun x _ => ne x }
  refine ⟨r,?_,fun x _ => by simp [r],fun x _ => by simp [r],?_,?_⟩
  · intro x t
    have left : ((r.step w m).pair x t).left = if decide (m x) = t then w x else 0 := by
      simp only [Step.pair,Step.cost,Row.step,r,sum_filter]
      rw [sum_eq_single x]
      · simp
      · intro y _ h
        simp [h]
      simp
    have right : ((r.step w m).pair x t).right = 0 := by
      simp [Step.pair,Step.cost,Row.step,r]
    constructor <;> simp only [left,right] <;> simp [r]
  · refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) full
    by_cases hx : m x <;> simp [r,Allowance.eval,hx]
  refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) mark
  by_cases hx : m x <;> simp [r,Allowance.eval,hx]

#print axioms scalar_row
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
