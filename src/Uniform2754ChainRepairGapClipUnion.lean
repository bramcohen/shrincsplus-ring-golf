import Uniform2754ChainRepairGapClipAdvance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {p : Pick (Fin n)} {m : Mask} {f : Bits 4}


theorem uniqueHit (b : ℕ) (y : Fin n → Choice) (z : Fin n → Fin (radix b)) :
    (∑ d : Mask,avg (fun t => Masks.ind (matchesMask b d y z t))) ≤ 1 := by
  rw [←avgSeries]
  have le (t) : (∑ d : Mask,Masks.ind (matchesMask b d y z t)) ≤ 1 := by
    by_cases e : ∃ d,matchesMask b d y z t
    · obtain ⟨a,h⟩ := e
      rw [sum_eq_single a]
      · simp [Masks.ind,h]
      · intro d _ ne
        have q : ¬matchesMask b d y z t := fun l => ne (by
          ext j
          exact not_iff_not.mp ((l j).symm.trans (h j)))
        simp [Masks.ind,q]
      · simp
    push Not at e
    simp [Masks.ind,e]
  refine (avgMono le).trans ?_
  cases isEmpty_or_nonempty (Fin (radix b)) with
  | inl h => simp [avg]
  | inr h => exact (avgConst _).le

theorem allPanel {V : Mask → ℕ → ℚ} {D : ℚ}
    (v : ∀ d i,0 ≤ V d i) (uV : ∀ d i,V d i ≤ D)
    (h : weight g u b p ≠ 0) (r : Restrict b g) :
    (∑ d : Mask,wholeBase g u b f m (fun y z => avg (fun t => Masks.ind (matchesMask b d y z t)) * V d (stays y)) p) /
      (radix b:ℚ)^n ≤ D * (tallyProduct u b n (atAge b g 0).card (load p) m f 3 (fun _ => 1) /
        discount m) := by
  rw [blockSum h r]
  unfold wholeBase
  conv_lhs => arg 1;rw [sum_comm]
  simp only [sum_div,mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [rawNormal,deferral g m i]
  by_cases e : p=pickBand g (picked i)
  swap
  · simp only [if_neg e,zero_div,mul_zero,sum_const_zero]
    exact le_rfl
  let G := ∏ j,basePrice (picked i j) (mark4 (picked i) j)
  have hn : 0 ≤ G := prod_nonneg fun j _ => basePos ..
  have nz : discount m ≠ 0 := by unfold discount;split <;> norm_num
  rw [if_pos e,mul_div_cancel_right₀ G nz,mul_comm D]
  have eq : (∑ _ : Fin n → Fin (radix b),G*D/(radix b:ℚ)^n) ≤ G*D := by
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    by_cases h0 : (radix b:ℚ)^n=0
    · rw [h0,zero_mul]
      exact mul_nonneg hn ((v _ _).trans (uV ∅ 0))
    rw [mul_div_cancel₀ _ h0]
  rw [sum_comm]
  refine le_trans ?_ eq
  refine sum_le_sum fun z _ => ?_
  simp only [if_pos e,←sum_div,←mul_sum]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hn) (by positivity)
  refine le_trans (sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (uV d _) ?_) ?_
  · unfold avg;exact div_nonneg (sum_nonneg fun a _ => by unfold Masks.ind;split <;> norm_num) (by positivity)
  rw [←sum_mul]
  exact mul_le_of_le_one_left ((v ∅ 0).trans (uV ∅ 0)) (uniqueHit ..)
#print axioms allPanel
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
