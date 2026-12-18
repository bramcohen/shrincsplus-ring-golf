import Uniform2754OutsideTripleOwnerRoute
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
open Finset Contacts Batch Tensor Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
variable {n t : ℕ} {k : Fin 3} {r : Ticket} {W : Bucket n → ℚ}
variable (S : Schedule n)

def grant (n : ℕ) : ℚ := 1/127 + 1/255 + ((n:ℚ)-3)/511

theorem grantNN (n : ℕ) : 0 ≤ grant n := by
  unfold grant
  linarith [Nat.cast_nonneg (α:=ℚ) n]

theorem adjacent {p q : Fin n → ℚ} (i : Fin n) (nn : ∀ a,0 ≤ W a)
    (pos : ∀ l,0 ≤ p l) (pos' : ∀ l,0 ≤ q l)
    (small : ∀ l, Repair.Local k t r W l (0,0) (p l))
    (large : ∀ l, Repair.Local k t r W l (0,1) (q l))
    (free : p i = 0) (blocked : q i = 1)
    (left : ∀ l, l ≠ i → p l = S.fee t 0 l)
    (right : ∀ l, l ≠ i → q l = S.fee t 1 l) (hn : n ≤ 28) :
    (∑ i,∑ l, ∑ a : Bucket n, if At k t r (0,0) (a i) ∧ At k t r (0,1) (a l)
      then W a else 0) ≤ (1/512 + grant n) * ∑ a,W a := by
  have card : ((univ.erase i).card:ℚ) + 1 = n := by
    exact_mod_cast (show (univ.erase i).card+1=n by
      rw [card_erase_add_one (mem_univ _),card_univ,Fintype.card_fin])
  have low : (∑ l,p l) ≤ grant n := by
    rw [←add_sum_erase _ _ (mem_univ i),free,zero_add]
    have e : ∀ l ∈ univ.erase i,p l = spanRate (S.prior t 9) (S.prior t 10) (1/127) (1/255) (1/511) l := by
      intro l hl
      rw [left l (mem_erase.mp hl).1]
      unfold fee span spanRate
      split_ifs <;> norm_num
    rw [sum_congr rfl e]
    refine (tierSum (S.scarce t 9) (S.scarce t 10) (by norm_num) (by norm_num)).trans ?_
    unfold grant
    linarith
  have high : (∑ l,q l) ≤ 1 + (1/255+1/511+25/1023) := by
    rw [←add_sum_erase _ _ (mem_univ i),blocked]
    apply add_le_add le_rfl
    have e : ∀ l ∈ univ.erase i,q l = spanRate (S.prior t 9) (S.prior t 10) (1/255) (1/511) (1/1023) l := by
      intro l hl
      rw [right l (mem_erase.mp hl).1]
      unfold fee span spanRate
      split_ifs <;> norm_num
    rw [sum_congr rfl e]
    refine (tierSum (S.scarce t 9) (S.scarce t 10) (by norm_num) (by norm_num)).trans ?_
    linarith [show (n:ℚ) ≤ 28 by exact_mod_cast hn]
  refine (peelTerms (x:=(0,0)) (y:=(0,1)) ((mem_tokens _).mpr (by decide))
    ((mem_tokens _).mpr (by decide)) (by decide) pos small large).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => nn a)
  have bound (l : Fin n) := (sum_le_sum_of_subset_of_nonneg (erase_subset l univ)
    (f:=q) (fun a _ _ => pos' a)).trans high
  refine (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (bound l) (pos l)).trans ?_
  rw [←sum_mul]
  unfold grant at *
  linarith [show (n:ℚ) ≤ 28 by exact_mod_cast hn]

#print axioms adjacent
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Interior.Schedule
