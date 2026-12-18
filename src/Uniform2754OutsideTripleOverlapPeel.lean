import Uniform2754OutsideTripleRepairPivot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch Function
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 22000
variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

/-- Both witnesses are charged in order, retaining the full weight on the
other tickets during each substitution. The diagonal contributes zero. -/
theorem peelTerms {x y : Token} (hx : x ∈ tokens) (hy : y ∈ tokens) (diff : x ≠ y)
    {p q : Fin n → ℚ} (pos : ∀ i,0 ≤ p i)
    (small : ∀ i, Local k t r W i x (p i)) (large : ∀ i, Local k t r W i y (q i)) :
    (∑ i,∑ l, ∑ a : Bucket n, if At k t r x (a i) ∧ At k t r y (a l) then W a else 0) ≤
      (∑ i,p i * ∑ l ∈ univ.erase i,q l) * ∑ a,W a := by
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have diag : (∑ a : Bucket n, if At k t r x (a i) ∧ At k t r y (a i) then W a else 0) = 0 := by
    apply sum_eq_zero
    intro a _
    exact if_neg fun h => diff (one (a:=a) (h:=i) hx hy h.1 h.2)
  rw [←add_sum_erase _ _ (mem_univ i),diag,zero_add,mul_sum (s:=univ.erase i),sum_mul]
  apply sum_le_sum
  intro l hl
  have ne := (mem_erase.mp hl).1
  let f := fun a : Bucket n => if At k t r y (a l) then W a else 0
  have second : (∑ a,f a) ≤ q l * ∑ a,W a := by
    apply pivot_bound f W l
    intro a
    simpa only [f,update_self] using large l a
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left second (pos i))
  apply pivot_bound _ f i
  intro a
  by_cases here : At k t r y (a l)
  · simpa only [f,update_self,update_of_ne ne,here,and_true,if_true] using small i a
  simp only [f,update_self,update_of_ne ne,here,and_false,if_false,sum_const_zero,mul_zero,le_refl]

theorem peelPair (nn : ∀ a,0 ≤ W a)
    (small : ∀ i, Local k t r W i (0,0) (1/511))
    (large : ∀ i, Local k t r W i (0,1) (1/1023)) (hn : n ≤ 28) :
    (∑ i,∑ l, ∑ a : Bucket n, if At k t r (0,0) (a i) ∧ At k t r (0,1) (a l)
      then W a else 0) ≤ 1/512 * ∑ a,W a := by
  refine (peelTerms (x:=(0,0)) (y:=(0,1)) ((mem_tokens _).mpr (by decide))
    ((mem_tokens _).mpr (by decide)) (by decide) (p:=fun _ => 1/511)
    (q:=fun _ => 1/1023) (fun _ => by norm_num) small large).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun a _ => nn a)
  simp only [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul]
  have a : (n:ℚ) ≤ 28 := by exact_mod_cast hn
  have b : ((n-1:ℕ):ℚ) ≤ 27 := by exact_mod_cast (show n-1 ≤ 27 by omega)
  calc
    _ ≤ (28:ℚ)*(1/511*(27*(1/1023))) := by gcongr
    _ ≤ 1/512 := by norm_num

#print axioms peelPair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
