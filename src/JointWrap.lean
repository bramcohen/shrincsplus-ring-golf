import Cohort
namespace Short2755.Primary.Trio.Track
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
variable {J : Type} [DecidableEq J]

def totalCost (s : Finset J) (f : J → Rate) (g : ℕ → ℚ) :=
  ∑ u ∈ s.powerset, weight f s u * g u.card

theorem addLabel (s : Finset J) (j : J) (h : j ∉ s) (f : J → Rate) (g : ℕ → ℚ) :
    totalCost (insert j s) f g = (f j).1 * totalCost s f g +
      (f j).2 * totalCost s f (fun n => g (n+1)) := by
  unfold totalCost
  rw [sum_powerset_insert h,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro u hu
    rw [quietWeight f h (mem_powerset.mp hu),mul_assoc]
  · apply sum_congr rfl
    intro u hu
    have a := mem_powerset.mp hu
    rw [hitWeight f h a,card_insert_of_notMem (show j ∉ u from fun t => h (a t)),mul_assoc]

theorem jointStep (q h c p a b : ℚ)
    (bound : q+h ≤ c) (hit : h ≤ c*p) (nn : 0 ≤ a) (inc : a ≤ b) :
    q*a+h*b ≤ c*((1-p)*a+p*b) := by
  have x := mul_le_mul_of_nonneg_right bound nn
  have y := mul_le_mul_of_nonneg_right hit (sub_nonneg.mpr inc)
  linarith only [x,y]

theorem jointDomination (s : Finset J) (f : J → Rate) (c p : J → ℚ)
    (mass : ∀ j ∈ s, (f j).1 + (f j).2 ≤ c j)
    (hit : ∀ j ∈ s, (f j).2 ≤ c j * p j)
    (valid : ∀ j ∈ s, 0 ≤ (f j).1 ∧ 0 ≤ (f j).2)
    (prob : ∀ j ∈ s, 0 ≤ p j ∧ p j ≤ 1)
    (g : ℕ → ℚ) (nn : ∀ n, 0 ≤ g n) (inc : Monotone g) :
    totalCost s f g ≤ (∏ j ∈ s, c j) * totalCost s (fun j => bern (p j)) g := by
  induction s using Finset.induction_on generalizing g with
  | empty => simp [totalCost,weight]
  | @insert j s hj ih =>
    have k := mem_insert_self j s
    have u := valid j k
    have z : ∀ i ∈ s, i ∈ insert j s := fun _ e => mem_insert_of_mem e
    have ih' := ih (fun i h => mass i (z i h)) (fun i h => hit i (z i h))
      (fun i h => valid i (z i h)) (fun i h => prob i (z i h))
    have a := ih' g nn inc
    have b := ih' (fun i => g (i+1)) (fun i => nn _) (fun _ _ e => inc (Nat.succ_le_succ e))
    let F := fun i => bern (p i)
    have pos (r : Finset J) (e : r ⊆ s) : 0 ≤ weight F s r := by
      apply mul_nonneg
      · exact prod_nonneg (fun i h => (prob _ (z _ (e h))).1)
      · exact prod_nonneg (fun i h => sub_nonneg.mpr (prob _ (z _ (mem_sdiff.mp h).1)).2)
    have cp : 0 ≤ ∏ i ∈ s, c i := by
      apply prod_nonneg
      intro i h
      have w := valid i (z i h)
      exact (add_nonneg w.1 w.2).trans (mass i (z i h))
    have nn' : 0 ≤ totalCost s F g :=
      sum_nonneg (fun r hr => mul_nonneg (pos r (mem_powerset.mp hr)) (nn _))
    have inc' : totalCost s F g ≤ totalCost s F (fun i => g (i+1)) :=
      sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (inc (Nat.le_succ _)) (pos r (mem_powerset.mp hr)))
    rw [addLabel s j hj,addLabel s j hj,prod_insert hj]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left a u.1) (mul_le_mul_of_nonneg_left b u.2)) ?_
    refine le_trans (jointStep _ _ _ _ _ _ (mass j k) (hit j k)
      (mul_nonneg cp nn') (mul_le_mul_of_nonneg_left inc' cp)) ?_
    unfold bern
    simp only
    exact le_of_eq (by ring)
#print axioms jointDomination
end
end Short2755.Primary.Trio.Track
