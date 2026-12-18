import Uniform2754OutsideTripleOwnerAdjacent
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {n t : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}
variable (S : Schedule n)

theorem groupGrant (H : Finset (Fin n)) (i : Fin n) (hi : i ∈ H)
    (nn : ∀ a,0 ≤ W a)
    (small : ∀ l, Repair.Local k t r W l (0,0) (if l∈H then 0 else S.fee t 0 l))
    (large : ∀ l, Repair.Local k t r W l (0,1) (if l∈H then 1 else S.fee t 1 l))
    (hn : n ≤ 28) :
    (∑ i,∑ l, ∑ a : Bucket n, if At k t r (0,0) (a i) ∧ At k t r (0,1) (a l)
      then W a else 0) ≤ (1/512 + H.card * grant n) * ∑ a,W a := by
  let A := S.prior t 9
  let B := S.prior t 10
  let p := fun l => if l ∈ H then (0:ℚ) else S.fee t 0 l
  let q := fun l => if l ∈ H then (1:ℚ) else S.fee t 1 l
  have pos (l) : 0 ≤ p l := ite_nonneg le_rfl (S.feeNN t l (by decide : 0≤1))
  have pos' (l) : 0 ≤ q l := ite_nonneg zero_le_one (S.feeNN t l (by decide : 1≤1))
  have low : (∑ l,p l) ≤ grant n := by
    rw [←add_sum_erase _ _ (mem_univ i),show p i=0 from if_pos hi,zero_add]
    have e (l) : p l ≤ spanRate A B (1/127) (1/255) (1/511) l := by
      unfold p A B fee span spanRate
      split_ifs <;> norm_num
    refine (sum_le_sum (fun l _ => e l)).trans
      ((tierSum (S.scarce t 9) (S.scarce t 10) (by norm_num) (by norm_num)).trans ?_)
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    have h : ((n-1:ℕ):ℚ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel (show 1≤n by have := i.isLt; omega)
    unfold grant
    linarith
  have high : (∑ l,q l) ≤ H.card + (1/255+1/511+26/1023) := by
    have e (l) : q l ≤ (if l ∈ H then (1:ℚ) else 0) + spanRate A B (1/255) (1/511) (1/1023) l := by
      unfold q A B fee span spanRate
      split_ifs <;> norm_num
    refine (sum_le_sum (fun l _ => e l)).trans ?_
    rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one,filter_mem_eq_inter,univ_inter]
    apply add_le_add le_rfl
    refine (tierSum (S.scarce t 9) (S.scarce t 10) (by norm_num) (by norm_num)).trans ?_
    rw [card_univ,Fintype.card_fin]
    linarith [show (n:ℚ) ≤ 28 by exact_mod_cast hn]
  refine (peelTerms (x:=(0,0)) (y:=(0,1)) ((mem_tokens _).mpr (by decide))
    ((mem_tokens _).mpr (by decide)) (by decide) (p:=p) (q:=q) pos small large).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => nn a)
  have bound (l : Fin n) := (sum_le_sum_of_subset_of_nonneg (erase_subset l univ)
    (f:=q) (fun a _ _ => pos' a)).trans high
  refine (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (bound l) (pos l)).trans ?_
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right low (by positivity)).trans ?_
  unfold grant
  linarith [show (n:ℚ) ≤ 28 by exact_mod_cast hn]

#print axioms groupGrant

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
