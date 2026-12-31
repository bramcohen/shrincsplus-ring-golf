import Alias29Balance
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
def prob (n : ℕ) (P : Bucket n → Ticket → Prop) : ℚ :=
 avg (fun a : Bucket n => avg (fun r : Ticket => Masks.ind (P a r)))
def unionProb (k : Fin 3) (n : ℕ) : ℚ := prob n (fun a r => ∃ j < 44, deepAt j k n a r)
def weightW (k : Fin 3) (q : ℕ) : ℚ := (npos k : ℚ) * Load.common k q * Load.unitCap k
theorem avg_mul {A : Type} [Fintype A] (c : ℚ) (f : A → ℚ) :
  avg (fun a => c * f a) = c * avg f := by
 unfold avg
 rw [← mul_sum, mul_div_assoc]
theorem deepSum_ind (k : Fin 3) {n : ℕ} (a : Bucket n) (r : Ticket) :
  ∑ j : Fin 44, Masks.ind (deepAt j.val k n a r) = Masks.ind (∃ j < 44, deepAt j k n a r) := by
 by_cases h : ∃ j < 44, deepAt j k n a r
 · obtain ⟨i, -, hi⟩ := h
   rw [deepSum k a r hi]
   exact (if_pos ⟨i, hi.2.1, hi⟩).symm
 · rw [show Masks.ind (∃ j < 44, deepAt j k n a r) = 0 from if_neg h]
   refine sum_eq_zero fun j _ => if_neg fun e => h ⟨j.val, j.isLt, e⟩
theorem deepRate_eq (k : Fin 3) (n : ℕ) : deepRate k n = Load.unitCap k * unionProb k n := by
 unfold deepRate occurrenceCost unionProb prob
 rw [← avgSeries, ← avg_mul]
 refine congrArg avg (funext fun a => ?_)
 rw [← mul_sum, ← avgSeries]
 exact congrArg (fun t => Load.unitCap k * t)
  (congrArg avg (funext fun r => deepSum_ind k a r))
theorem large_cut :
  largeBill (during deepRate) =
   ∑ k : Fin 3, ∑ i ∈ range 98,
     (if 28 < i + 1 ∧ i + 1 < edgeCut k then weightW k (i+1) * unionProb k (i+1) else 0) := by
 unfold largeBill Load.unscaled
 refine sum_congr rfl fun k _ => ?_
 rw [mul_sum]
 refine sum_congr rfl fun i _ => ?_
 unfold during weightW
 dsimp only
 by_cases h1 : 28 < i + 1 <;> by_cases h2 : i + 1 < edgeCut k <;> simp [h1, h2, deepRate_eq]
 all_goals ring
theorem ind_nonneg (P : Prop) : 0 ≤ Masks.ind P := by
 unfold Masks.ind; split_ifs <;> norm_num
theorem ind_le_sum {ι : Type} (S : Finset ι) (P : ι → Prop) (i : ι) (hi : i ∈ S) (h : P i) :
  (1 : ℚ) ≤ ∑ j ∈ S, Masks.ind (P j) := by
 have := single_le_sum (fun j _ => ind_nonneg (P j)) hi
 rwa [show Masks.ind (P i) = 1 from if_pos h] at this
theorem sum_ind_nonneg {ι : Type} (S : Finset ι) (P : ι → Prop) :
 (0 : ℚ) ≤ ∑ j ∈ S, Masks.ind (P j) := sum_nonneg fun j _ => ind_nonneg (P j)
theorem avg_fsum {A ι : Type} [Fintype A] (S : Finset ι) (f : A → ι → ℚ) :
  avg (fun a => ∑ i ∈ S, f a i) = ∑ i ∈ S, avg (fun a => f a i) := by
 unfold avg
 rw [sum_comm, sum_div]
theorem prob_sum (n : ℕ) {ι : Type} (S : Finset ι) (E : ι → Bucket n → Ticket → Prop) :
  avg (fun a : Bucket n => avg (fun r : Ticket => ∑ i ∈ S, Masks.ind (E i a r))) =
   ∑ i ∈ S, prob n (E i) := by
 unfold prob
 rw [← avg_fsum]
 exact congrArg avg (funext fun a => avg_fsum S _)
theorem union_split (k : Fin 3) (n : ℕ) (A : Bucket n → Ticket → Prop) :
  unionProb k n ≤ prob n (fun a r => ¬ A a r) +
   ∑ j ∈ range 26, prob n (fun a r => deepAt j k n a r ∧ A a r) +
   ∑ j ∈ Ico 26 36, prob n (fun a r => deepAt j k n a r ∧ A a r) +
   ∑ j ∈ Ico 36 44, prob n (deepAt j k n) := by
 rw [← prob_sum, ← prob_sum, ← prob_sum]
 unfold prob unionProb prob
 rw [← avgPlus, ← avgPlus, ← avgPlus]
 refine avgMono fun a => ?_
 rw [← avgPlus, ← avgPlus, ← avgPlus]
 refine avgMono fun r => ?_
 have n1 := ind_nonneg (¬ A a r)
 have n2 := sum_ind_nonneg (range 26) (fun j => deepAt j k n a r ∧ A a r)
 have n3 := sum_ind_nonneg (Ico 26 36) (fun j => deepAt j k n a r ∧ A a r)
 have n4 := sum_ind_nonneg (Ico 36 44) (fun j => deepAt j k n a r)
 by_cases h : ∃ j < 44, deepAt j k n a r
 · rw [show Masks.ind (∃ j < 44, deepAt j k n a r) = 1 from if_pos h]
   obtain ⟨j, hj, e⟩ := h
   by_cases hA : A a r
   · by_cases j1 : j < 26
     · have := ind_le_sum (range 26) (fun j => deepAt j k n a r ∧ A a r) j
        (mem_range.mpr j1) ⟨e, hA⟩
       linarith
     by_cases j2 : j < 36
     · have := ind_le_sum (Ico 26 36) (fun j => deepAt j k n a r ∧ A a r) j
        (mem_Ico.mpr ⟨by omega, j2⟩) ⟨e, hA⟩
       linarith
     · have := ind_le_sum (Ico 36 44) (fun j => deepAt j k n a r) j
        (mem_Ico.mpr ⟨by omega, hj⟩) e
       linarith
   · rw [show Masks.ind (¬ A a r) = 1 from if_pos hA]
     linarith
 · rw [show Masks.ind (∃ j < 44, deepAt j k n a r) = 0 from if_neg h]
   linarith
theorem weightW_nonneg (k : Fin 3) (q : ℕ) : 0 ≤ weightW k q := by
 unfold weightW Load.common
 have := Load.capPos k
 positivity
def live (k : Fin 3) (i : ℕ) : Prop := 28 < i + 1 ∧ i + 1 < edgeCut k
theorem large_rows (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
  (s₁ s₂ s₃ s₄ : ℚ)
  (hs : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
    2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ s₁)
  (he : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) * (prob (i+1) (fun a r => ¬ A k (i+1) a r) +
      ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)) else 0) ≤ s₂)
  (hm : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) *
      ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)
    else 0) ≤ s₃)
  (hf : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
    else 0) ≤ s₄) :
  10^6 * largeBill (during deepRate) ≤ (s₁ + s₂ + s₃ + s₄) / 2^20 := by
 rw [le_div_iff₀ (by norm_num), large_cut, mul_sum, sum_mul]
 refine le_trans ?_ (add_le_add (add_le_add (add_le_add hs he) hm) hf)
 simp only [← sum_add_distrib]
 refine sum_le_sum fun k _ => ?_
 rw [mul_sum, sum_mul]
 refine sum_le_sum fun i _ => ?_
 have hw := weightW_nonneg k (i+1)
 have hc : (0:ℚ) ≤ 2^20 * 10^6 * weightW k (i+1) := by positivity
 have hsplit := union_split k (i+1) (A k (i+1))
 have hu : 0 ≤ unionProb k (i+1) := by
  unfold unionProb prob
  exact le_trans (by simp [avg]) (avgMono fun a => avgMono fun r => ind_nonneg _)
 by_cases hl : live k i
 · rw [if_pos (show 28 < i + 1 ∧ i + 1 < edgeCut k from hl)]
   by_cases hq : 46 ≤ i + 1
   · rw [if_pos ⟨hl, hq⟩, if_neg (fun h => by omega), if_neg (fun h => by omega),
      if_neg (fun h => by omega)]
     nlinarith
   · rw [if_neg (fun h => hq h.2), if_pos ⟨hl, by omega⟩, if_pos ⟨hl, by omega⟩,
      if_pos ⟨hl, by omega⟩]
     have := mul_le_mul_of_nonneg_left hsplit hc
     nlinarith
 · rw [if_neg (show ¬ (28 < i + 1 ∧ i + 1 < edgeCut k) from hl), if_neg (fun h => hl h.1), if_neg (fun h => hl h.1), if_neg (fun h => hl h.1),
    if_neg (fun h => hl h.1)]
   norm_num
theorem large_note (A : (k : Fin 3) → (n : ℕ) → Bucket n → Ticket → Prop)
  (hs : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ 46 ≤ i + 1 then
    2^20 * 10^6 * weightW k (i+1) * unionProb k (i+1) else 0) ≤ 5284316)
  (he : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) * (prob (i+1) (fun a r => ¬ A k (i+1) a r) +
      ∑ j ∈ range 26, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)) else 0)
      ≤ 390492639)
  (hm : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) *
      ∑ j ∈ Ico 26 36, prob (i+1) (fun a r => deepAt j k (i+1) a r ∧ A k (i+1) a r)
    else 0) ≤ 9286386)
  (hf : ∑ k : Fin 3, ∑ i ∈ range 98, (if live k i ∧ i + 1 < 46 then
    2^20 * 10^6 * weightW k (i+1) * ∑ j ∈ Ico 36 44, prob (i+1) (deepAt j k (i+1))
    else 0) ≤ 114961936) :
  10^6 * largeBill (during deepRate) ≤ 520025277 / 2^20 := by
 have := large_rows A _ _ _ _ hs he hm hf
 norm_num at this ⊢
 linarith
#print axioms deepSum_ind
#print axioms deepRate_eq
#print axioms large_cut
#print axioms union_split
#print axioms large_rows
#print axioms large_note
end
end Short2755.Primary.RootGame.Alias29.Reentry
