import Uniform2754OutsideTripleOverlapPeel
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {n t : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}

def spanRate (A B : Finset (Fin n)) (x y z : ℚ) (i : Fin n) :=
  if i ∈ A then x else if i ∈ B then y else z

theorem tierSum {A B S : Finset (Fin n)} (ha : A.card ≤ 1) (hb : B.card ≤ 1)
    {x y z : ℚ} (a : z ≤ x) (b : z ≤ y) :
    (∑ i ∈ S,spanRate A B x y z i) ≤ S.card*z + (x-z) + (y-z) := by
  have one (U : Finset (Fin n)) (hu : U.card ≤ 1) (q : ℚ) (hq : 0 ≤ q) :
      (∑ i ∈ S, if i ∈ U then q else 0) ≤ q := by
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have ub : (S.filter (· ∈ U)).card ≤ 1 :=
      (card_le_card (fun i hi => (mem_filter.mp hi).2)).trans hu
    exact mul_le_of_le_one_left hq (by exact_mod_cast ub)
  calc
    _ ≤ ∑ i ∈ S,(z + (if i ∈ A then x-z else 0) + (if i ∈ B then y-z else 0)) := by
      apply sum_le_sum
      intro i _
      unfold spanRate
      split_ifs <;> linarith
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
      exact add_le_add (add_le_add le_rfl (one A ha _ (sub_nonneg.mpr a))) (one B hb _ (sub_nonneg.mpr b))

theorem mixedPair {A B : Finset (Fin n)} (ha : A.card ≤ 1) (hb : B.card ≤ 1)
    (nn : ∀ a,0 ≤ W a)
    (small : ∀ i, Local k t r W i (0,0) (spanRate A B (1/127) (1/255) (1/511) i))
    (large : ∀ i, Local k t r W i (0,1) (spanRate A B (1/255) (1/511) (1/1023) i)) (hn : n ≤ 28) :
    (∑ i,∑ l, ∑ a : Bucket n, if At k t r (0,0) (a i) ∧ At k t r (0,1) (a l)
      then W a else 0) ≤ 1/512 * ∑ a,W a := by
  let p := spanRate A B (1/127) (1/255) (1/511)
  let q := spanRate A B (1/255) (1/511) (1/1023)
  have pos (i) : 0 ≤ p i := by unfold p spanRate; split_ifs <;> norm_num
  refine (peelTerms (x:=(0,0)) (y:=(0,1)) ((mem_tokens _).mpr (by decide))
    ((mem_tokens _).mpr (by decide)) (by decide) (p:=p) (q:=q) pos small large).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => nn a)
  have lower : (∑ i,p i) ≤ 1/127 + 1/255 + 26/511 := by
    refine (tierSum ha hb (by norm_num) (by norm_num)).trans ?_
    rw [card_univ,Fintype.card_fin]
    linarith [show (n:ℚ) ≤ 28 by exact_mod_cast hn]
  have upper (i : Fin n) : (∑ l ∈ univ.erase i,q l) ≤ 1/255 + 1/511 + 25/1023 := by
    refine (tierSum ha hb (by norm_num) (by norm_num)).trans ?_
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    linarith [show ((n-1:ℕ):ℚ) ≤ 27 by exact_mod_cast (show n-1≤27 by omega)]
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (upper i) (pos i))).trans ?_
  rw [←sum_mul]
  exact (mul_le_mul_of_nonneg_right lower (by norm_num : (0:ℚ) ≤ 1/255 + 1/511 + 25/1023)).trans
    (by norm_num)

#print axioms mixedPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
