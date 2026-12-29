import RetainFrontClip2752
import RetainRearCatalogue2752
import Uniform2754OrdinaryHistoryDrawRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
open Contacts Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
open Wide.History2754.Witness
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem last_pos {j : ℕ} (hj : 0 < j) : 0 < last j := by
  have := size_pos j
  rw [double_last hj] at this
  omega

theorem near_options {j n : ℕ} (hj : 0 < j) (hu : j ≤ 8) (hn : 0 < n) :
    Repeated.allowed false j n = options 8 j n := by
  have a := double_last hj
  have b := last_pos hj
  have c := last_mul hj hu
  ext x
  simp only [Repeated.allowed, Bool.false_eq_true, if_false, Full2754.offsets, options, mem_filter,
    mem_Icc, mem_Ico, show 2^(9-8 : ℕ) = (2 : ℕ) by decide]
  change (_ ∧ _) ↔ (0 ≤ x ∧ x ≤ last j) ∧ _
  by_cases hx : x ≤ last j
  · exact and_congr (by omega) Iff.rfl
  have p := half_pos j
  have d := mul_le_mul_of_nonneg_right (show last j+1 ≤ x by omega) p.le
  have z : Wave.amount 512 10 j x = 0 := by
    unfold Wave.amount
    rw [show 10-j-1 = 9-j by omega]
    change (min 512 ((2*x+1)*half j) - max 0 ((2*x-1)*half j)).toNat = 0
    apply Int.toNat_of_nonpos
    have e := min_le_left (512 : ℤ) ((2*x+1)*half j)
    have f := le_max_right (0 : ℤ) ((2*x-1)*half j)
    linarith
  rw [z]
  omega

theorem far_options {j n : ℕ} (hj : 0 < j) (hu : j ≤ 8) (hn : 0 < n) :
    Repeated.allowed true j n =
      (Icc (last j) (last j + last (j-1))).filter fun x =>
        (if x = last j ∨ x = last j + last (j-1) then half j else 2*half j).toNat - 2 = n := by
  ext x
  simp only [Repeated.allowed, if_true, Full2754.Positive.stripOffsets, mem_filter, mem_Icc, mem_Ico]
  by_cases one : j = 1
  · subst j
    norm_num [last, size]
    by_cases h : x = 1
    · subst x
      norm_num [Ordinary2754.Second.fee, half, size]
    · omega
  have two : 2 ≤ j := by omega
  have a := double_last hj
  have b := last_pos hj
  have c := last_mul hj hu
  have e := quarter_span two
  have m : last (j-1)*half j = 128 := by
    rw [e, mul_assoc] at c
    omega
  unfold Ordinary2754.Second.fee
  rw [show 10-j-1 = 9-j by omega]
  change (1 ≤ x ∧ x < size j) ∧ (min 768 ((2*x+1)*half j) - max 512 ((2*x-1)*half j)).toNat - 2 = n ↔ _
  rw [strip_clip (x := x) (half_pos j) m c]
  split <;> omega

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
open Contacts Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
open Wide.History2754.Witness
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem positive_key {j : ℕ} (hu : j < 8) : 0 < key j :=
  Nat.zero_le _ |>.trans_lt (key_anti hu le_rfl)

theorem far_edge {j : ℕ} (hj : 0 < j) (hu : j < 8) :
    Repeated.allowed true j (key j) = {last j, last j + last (j-1)} := by
  have a := half_pos (j+1)
  have b := half_step hu.le
  have c := last_nonneg (j-1)
  rw [far_options hj hu.le (positive_key hu), key]
  ext x
  simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]
  split <;> omega

theorem far_inner {j : ℕ} (hu : j < 8) :
    Repeated.allowed true (j+1) (key j) = Icc (last (j+1)+1) (last (j+1)+last j-1) := by
  have a := half_pos (j+1+1)
  have b := half_step (j := j+1) hu
  have c := half_step hu.le
  rw [far_options (by omega) hu (positive_key hu), key, show j.succ - 1 = j by omega]
  ext x
  simp only [mem_filter, mem_Icc, Nat.succ_eq_add_one]
  split <;> omega

private theorem key_inj {j k : ℕ} (hj : j ≤ 8) (hk : k ≤ 8)
    (e : key j = key k) : j = k := by
  rcases lt_trichotomy j k with h|h|h
  · have := key_anti h hk
    omega
  · exact h
  · have := key_anti h hj
    omega

theorem first_pair {j k : ℕ} (hu : j < 8) (hk : 0 < k) (ht : k ≤ 8)
    {far : Bool} (h : (Repeated.allowed far k (key j)).Nonempty) : k = j ∨ k = j+1 := by
  cases far with
  | false =>
    rw [near_options hk ht (positive_key hu), shape k _ ht] at h
    rcases h with e|⟨i,_,rfl,e⟩
    · exact Or.inl (key_inj ht hu.le e.symm)
    · exact Or.inr (congrArg Nat.succ (key_inj (by omega) hu.le e.symm))
  | true =>
    rw [far_options hk ht (positive_key hu)] at h
    obtain ⟨x,hx⟩ := h
    have e := (mem_filter.mp hx).2
    split at e
    · exact Or.inl (key_inj ht hu.le e)
    · have a : key (k-1) = key j := by
        rw [key, half_step (j := k-1) (by omega), Nat.sub_add_cancel hk]
        exact e
      have := key_inj (show k-1 ≤ 8 by omega) hu.le a
      omega

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
open Contacts Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size)
open Wide.History2754.Witness
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem first_edge {j : ℕ} (hj : 0 < j) (hu : j < 8) (far : Bool) :
    (Repeated.allowed far j (key j)).card = (if far ∧ j = 1 then 1 else 2) ∧
    (0 ∈ Repeated.allowed far j (key j) ↔ far = false) := by
  have a := last_pos hj
  cases far with
  | false =>
    rw [near_options hj hu.le (positive_key hu), key, endpoints j hu.le]
    simp [ne_of_lt a]
  | true =>
    rw [far_edge hj hu]
    by_cases e : j = 1
    · subst j
      norm_num [last, size]
    have b := last_pos (show 0 < j-1 by omega)
    have c : last j ≠ last j + last (j-1) := by omega
    simp [e, c]
    omega

theorem first_inner {j : ℕ} (hj : 0 < j) (hu : j < 8) (far : Bool) :
    (Repeated.allowed far (j+1) (key j)).card = (2^(j-far.toNat)-1 : ℕ) ∧
    0 ∉ Repeated.allowed far (j+1) (key j) := by
  cases far with
  | false =>
    rw [near_options (by omega) hu (positive_key hu), key, interior j hu, Int.card_Icc]
    have h : size j = ((2^j : ℕ) : ℤ) := by simp [size]
    simp only [Bool.toNat_false, Nat.sub_zero, h, mem_Icc]
    omega
  | true =>
    rw [far_inner hu, Int.card_Icc]
    have h : last j = ((2^(j-1) : ℕ) : ℤ) := by
      cases j with
      | zero => omega
      | succ i => simp [last_succ, size]
    have a := last_nonneg (j+1)
    simp only [Bool.toNat_true, h, mem_Icc]
    omega

theorem first_depths {j : ℕ} (hj : 0 < j) (hu : j < 8) (far : Bool) :
    Repeated.depths far (key j) =
      insert j (if 0 < (2^(j-far.toNat)-1 : ℕ) then {j+1} else ∅) := by
  ext k
  rw [Repeated.depths, mem_filter, mem_Icc, mem_insert]
  by_cases a : k = j
  · subst k
    have h := (first_edge hj hu far).1
    rw [← card_pos]
    split at h <;> omega
  by_cases b : k = j+1
  · subst k
    rw [← card_pos, (first_inner hj hu far).1]
    split
    · rw [mem_singleton]; omega
    · simp only [notMem_empty, or_false]; omega
  have h : ¬ ((1 ≤ k ∧ k ≤ 8) ∧ (Repeated.allowed far k (key j)).Nonempty) := by
    rintro ⟨⟨l,u⟩,e⟩
    exact (first_pair hu l u e).elim a b
  split <;> simp [a, b, h]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.RearGeometry2752
