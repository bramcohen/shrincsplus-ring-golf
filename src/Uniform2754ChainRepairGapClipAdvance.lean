import Uniform2754ChainRepairGapClipFull
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {p : Pick (Fin n)} {m : Mask} {f : Bits 4}

theorem basePos (r : Choice) (t : Bool) : 0 ≤ basePrice r t := by
  unfold basePrice prepaid
  split_ifs <;> positivity

theorem onePanel (d : Mask) {V : ℕ → ℚ} {D : ℚ}
    (v : ∀ i,0 ≤ V i) (uV : ∀ i,V i ≤ D)
    (h : weight g u b p ≠ 0) (r : Restrict b g) :
    wholeBase g u b f m (fun y z => avg (fun t => Masks.ind (matchesMask b d y z t)) * V (stays y)) p /
      (radix b:ℚ)^n ≤ D * (tallyProduct u b n (atAge b g 0).card (load p) m f 3 (fun _ => 1) /
        discount m) := by
  rw [blockSum h r]
  unfold wholeBase
  simp only [sum_div,mul_sum]
  refine sum_le_sum fun l _ => sum_le_sum fun i _ => ?_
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
      exact mul_nonneg hn ((v _).trans (uV 0))
    rw [mul_div_cancel₀ _ h0]
  refine le_trans ?_ eq
  refine sum_le_sum fun z _ => div_le_div_of_nonneg_right ?_ (by positivity)
  rw [if_pos e]
  refine mul_le_mul_of_nonneg_left ?_ hn
  exact (mul_le_of_le_one_left (v _) (passGate _)).trans (uV _)
#print axioms onePanel
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
