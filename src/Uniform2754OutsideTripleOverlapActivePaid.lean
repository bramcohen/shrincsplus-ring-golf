import Uniform2754OutsideTripleOverlapActiveDeep
import Uniform2754OutsideTripleOwnerPins
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic.Active
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 21000

def W := weightedCost 0 r (D.weight 0 r) (three 5 names)

theorem one : W sample = 1 := by
  unfold W weightedCost
  rw [fromPins (by decide) witness,weight,Masks.ind,if_pos paid,one_mul]

private theorem posSum {X : Type} [Fintype X] (f : X → ℚ) (nn : ∀ x, 0 ≤ f x)
    (x : X) (p : 0 < f x) : 0 < ∑ y, f y :=
  p.trans_le (single_le_sum (fun y _ => nn y) (mem_univ _))

set_option linter.constructorNameAsVariable false in
theorem activeObstruction (q : ℚ) (lt : q<1) :
    ¬ Repair.Local 0 9 r W 5 (1,2) q := by
  intro cap
  let f := fun x => W (update sample 5 x)
  have pos : 0 < ∑ x,f x := by
    refine posSum f (fun _ => mul_nonneg (indNN _) (indNN _)) (sample 5) ?_
    simp [f,one]
  have h := cap sample
  have eq (x) : (if At 0 9 r (1,2) x then W (update sample 5 x) else 0) = f x := by
    by_cases e : D.along 0 r (update sample 5 x)
    · have z := forced _ e
      rw [update_self] at z
      exact if_pos z
    simp [f,W,weightedCost,weight,Masks.ind,e]
  simp_rw [eq] at h
  exact (not_le_of_gt (mul_lt_of_lt_one_left pos lt)) h

#print axioms activeObstruction
#print axioms one
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Traffic.Active
