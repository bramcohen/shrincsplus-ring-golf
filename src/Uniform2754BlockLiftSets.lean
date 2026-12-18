import Uniform2754BlockLift

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical

variable {R I X : Type} [CommSemiring R] [Fintype I] [Fintype X] [DecidableEq I]
def following (on : X → Bool) (x : I → X) : Finset I := univ.filter (fun i => on (x i))
def mass (on : X → Bool) (w : X → R) (d : Bool) :=
  ∑ x, if on x = d then w x else 0
theorem mass_total (on : X → Bool) (w : X → R) :
    mass on w false + mass on w true = ∑ x, w x := by
  unfold mass
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  cases on x <;> simp

theorem fixed_set (on : X → Bool) (w : X → R) (S : Finset I) :
    (∑ x : I → X, if following on x = S then ∏ i, w (x i) else 0) =
      mass on w false ^ (Fintype.card I - S.card) * mass on w true ^ S.card := by
  let p := fun i (x : X) => if on x = decide (i ∈ S) then w x else 0
  have q (x : I → X) : (∏ i, p i (x i)) =
      if following on x = S then ∏ i, w (x i) else 0 := by
    by_cases e : ∀ i, on (x i) = decide (i ∈ S)
    · have a : following on x = S := by ext i;simp [following,e i]
      simp [p,e,a]
    · have a : following on x ≠ S := by
        intro eq
        apply e
        intro i
        rw [←eq]
        simp [following]
      push Not at e
      obtain ⟨i,b⟩ := e
      rw [if_neg a]
      exact prod_eq_zero (mem_univ i) (by simp [p,b])
  simp_rw [←q]
  rw [←Fintype.prod_sum,←prod_sdiff (subset_univ S)]
  congr 1
  · rw [←card_univ,←card_sdiff_of_subset (subset_univ S),←prod_const]
    exact prod_congr rfl fun i hi => by simp [p,(mem_sdiff.mp hi).2,mass]
  · rw [←prod_const]
    exact prod_congr rfl fun i hi => by simp [p,hi,mass]

theorem subset_lift (H d : ℕ) (a b : R) (s : Finset I) :
    (∑ S ∈ s.powerset, if S.card+d < H then a^(s.card-S.card) * b^S.card else 0) =
      kept H s.card d a b 1 := by
  rw [sum_powerset_apply_card (fun c => if c+d < H then a^(s.card-c)*b^c else 0)]
  unfold kept lift
  rw [active_set,sum_filter]
  apply sum_congr rfl
  intro i _
  split <;> simp [nsmul_eq_mul,weight,mul_assoc]
#print axioms fixed_set
#print axioms subset_lift

end
end Alias29.U2754.BlockLift

