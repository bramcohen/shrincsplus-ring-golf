import Uniform2754OutsideTripleDestinationStencil
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

variable {H X : Type} [Fintype H] [DecidableEq H] [DecidableEq X]

def jointAt (x y : Site) (e : H → Site) :=
  avg fun c : H → Column => jointPay x y (fun j => realize (e j) (c j))

theorem jointPositive (x y : Site) (e : H → Site) : 0 ≤ jointAt x y e := by
  unfold jointAt avg
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num [PhysicalRanks.uniform]) (by unfold Masks.ind;split <;> norm_num)

theorem jointMomentEq (x y : Site) (w : H → Site → ℚ) :
    jointMoment x y w = ∑ e, (∏ j,w j (e j))*jointAt x y e := by
  rw [jointMoment,Masks.average,←couple.sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rw [jointAt,avg,Fintype.card_fun,Nat.cast_pow,sum_div,mul_sum]
  apply sum_congr rfl
  intro c _
  change (∏ j, w j (e j) / (Fintype.card Column:ℚ)) *
    jointPay x y (fun j => realize (e j) (c j)) = _
  rw [prod_div_distrib,prod_const,card_univ]
  ring

theorem jointTransfer (p : X → Path) (S : H → Finset X) (x y : Site) (M a r : H → ℚ)
    (h : ∀ j, JointQuote p (S j) x y (M j) (a j) (r j)) :
    (∑ v ∈ Fintype.piFinset S, jointAt x y (sitesOf p v)) ≤
      (∏ j,M j) * jointMoment x y (fun j => jointLaw x y (a j) (r j)) := by
  have nn (j) := (Nat.cast_nonneg _).trans (h j).mass
  by_cases pos : ∀ j, 0 < M j
  · let W := fun j => jointDist p (S j) x y (M j)
    have k (j) := (h j).pad (pos j)
    have q := dominatesJoint x y W (fun j => jointLaw x y (a j) (r j))
      (fun j => (k j).1) (fun j => (k j).2.1) (fun j => (k j).2.2.1)
      (fun j => (k j).2.2.2.1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left q (prod_nonneg fun j _ => nn j))
    rw [countProjection p S (jointAt x y),jointMomentEq,mul_sum]
    apply sum_le_sum
    intro e _
    rw [←mul_assoc,←prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (prod_le_prod (fun _ _ => Nat.cast_nonneg _)
      (fun j _ => (k j).2.2.2.2 (e j))) (jointPositive ..)
  push Not at pos
  obtain ⟨j,e⟩ := pos
  have z := le_antisymm e (nn j)
  have emp : S j = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero
    (by exact_mod_cast ((h j).mass.trans e)))
  have no : Fintype.piFinset S = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    have k := Fintype.mem_piFinset.mp hy j
    rw [emp] at k
    exact notMem_empty _ k
  rw [no,sum_empty,prod_eq_zero (mem_univ j) z,zero_mul]

#print axioms jointTransfer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
