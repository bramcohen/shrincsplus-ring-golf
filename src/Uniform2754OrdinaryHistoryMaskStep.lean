import Uniform2754OrdinaryHistoryResidual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2350000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}


variable {X : Type} {u : ℕ} {p : X → Path} {key : X → Fin u}
theorem maskStep [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u) (b : Fin 11)
    (m t : Paired.Mask) (mark : Marks H) (ok : Paired.safe mark)
    {F : (H → Path) → ℚ} {V : Amount H}
    (lo : ∀ a, 0≤F a) (hi : ∀ g r, 0≤V g r)
    (next : Bridge p key w b mark F V) :
    Advances p key w b.val (fun a => avg (realWord w b.val t m F a))
      (fun g => jointSum g u b.val (flipWord w (4*b.val)) t mark (afterCost b m V g) /
        (radix b.val:ℚ)^Fintype.card H) := by
  intro S M g hp old
  simp only [avg,←sum_div,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have nz (j) := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw (old j))
  refine dutyJoint hu hw hp b.isLt old mark nz ok
    (fun x z => realWord w b.val t m F (p ∘ x) z) ?_ ?_
    (afterCost b m V g) ?_ ?_
  · intro x z
    rw [realWord];split
    · exact mul_nonneg (nonnegAvg _) (lo _)
    exact le_rfl
  · intro x z e
    exact Classical.byContradiction fun n => e (if_neg n)
  · intro r z;exact mul_nonneg (nonnegAvg _) (hi _ _)
  intro r T N sub ne model h z
  have v := next S M g hp old r T N sub ne model h
  rw [afterCost,mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v (nonnegAvg _))
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have l (j : H) := model j (x j) (Fintype.mem_piFinset.mp hx j)
  rw [realWord];split
  · simp only [allDigits (p ∘ x) w b.val l]
    exact le_rfl
  exact mul_nonneg (nonnegAvg _) (lo _)

#print axioms maskStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
