import Uniform2752PlayerPathReal
import Uniform2754Menu

/-! A comparison on two independent arguments within one fixed-side
class. Partition only by the side data, never by previous equalities. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
open Finset
open Short2755.Windows (floorQ)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 2000

variable {Z A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def JointLaw (s : Finset Z) (obs : Z → A × A) (u v : A → ℚ) : Prop :=
  ∀ a, ((s.filter fun z => obs z = a).card : ℚ) = s.card * (u a.1 * v a.2)

def weight (u v : A → ℚ) (accept : A × A → Prop) : ℚ :=
  ∑ a, u a.1 * v a.2 * ind (accept a)

theorem fixed_side (s : Finset Z) (event : Z → Prop) (obs : Z → A × A)
    (u v : A → ℚ) (accept : A × A → Prop)
    (law : JointLaw s obs u v) (agree : ∀ z ∈ s, event z ↔ accept (obs z))
    (cap : weight u v accept ≤ floorQ) :
    (∑ z ∈ s, ind (event z)) ≤ s.card * floorQ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg s.card))
  rw [← sum_fiberwise (s := s) (g := obs) (f := fun z => ind (event z)), weight, mul_sum]
  refine le_of_eq (sum_congr rfl fun a _ => ?_)
  calc
    _ = ∑ _z ∈ s.filter (fun z => obs z = a), ind (accept a) := by
      refine sum_congr rfl fun z hz => ?_
      obtain ⟨mem,eq⟩ := mem_filter.mp hz
      rw [propext (agree z mem),eq]
    _ = _ := by rw [sum_const,nsmul_eq_mul,law a,mul_assoc]

theorem average_side (s : Finset Z) (event : Z → Prop) (side : Z → B)
    (bound : ∀ b, let t := s.filter fun z => side z = b
      t.Nonempty → (∑ z ∈ t, ind (event z)) ≤ t.card * floorQ) :
    (∑ z ∈ s, ind (event z)) ≤ s.card * floorQ := by
  rw [show (s.card : ℚ) * floorQ = ∑ _z ∈ s, floorQ by rw [sum_const,nsmul_eq_mul],
    ← sum_fiberwise (s := s) (g := side) (f := fun z => ind (event z)),
    ← sum_fiberwise (s := s) (g := side) (f := fun _ => floorQ)]
  refine sum_le_sum fun b _ => ?_
  rw [sum_const,nsmul_eq_mul]
  by_cases ne : (s.filter fun z => side z = b).Nonempty
  · exact bound b ne
  · simp [not_nonempty_iff_eq_empty.mp ne]

open Uniform2754.Menu in
theorem nonce_weight : weight mass mass (fun a => a.1 = a.2) ≤ floorQ := by
  rw [weight,Fintype.sum_prod_type]
  have cap : m ≤ floorQ := by decide +kernel
  calc
    _ = ∑ a, mass a * mass a := by
      refine sum_congr rfl fun a _ => ?_
      simp [ind]
    _ ≤ ∑ a, mass a * m := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (Uniform2754.Menu.mass_le a) ?_
      unfold mass
      exact div_nonneg (Nat.cast_nonneg _) (by decide +kernel)
    _ ≤ floorQ := by rw [← sum_mul,mass_one,one_mul]; exact cap

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.MenuRisk
