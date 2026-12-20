import Uniform2754HighSourceOrderedEventOrdDenseGeometry
import Uniform2754HighSourceOrderedEventOrdDenseBudget

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
namespace Dense
open Finset
noncomputable section
local notation "C" => ZMod 2049
local notation "U" => (8628 / 100000 : ℚ)
set_option maxHeartbeats 1000000

variable (s : Bool) (K R : Finset C) (n r : ℕ)

theorem gap_price (hr : R.card ≤ 2) (hkr : K.card ≤ n+r) (hr1 : 1 ≤ r)
    {x : C} (hx : x ∈ K ∪ R) (hy : x+2 ∈ K ∪ R)
    (hgap : ∃ z, z ∉ K ∪ R) (hit miss : Prop) [Decidable hit] [Decidable miss] (hden : 291 ≤ K.card ∨ ¬ miss)
    (hi : hit → ∃ c ∈ K ∪ R, Far x c)
    (hm : miss → x+1 ∉ K ∪ R ∧ x-1 ∉ K ∪ R) :
    (if hit then 6.06 else 1.11) * P s K R ≤
      (if miss then 1 else 6) * budget s n r := by
  by_cases hl : 1000 ≤ K.card
  · have hs := count_starts hx hy hgap False miss (fun h => h.elim) hm (fun h => h.elim)
    by_cases m : miss <;> by_cases h : hit <;>
      simp only [m,h,if_true,if_false] at hs ⊢ <;>
      exact pay s K R hr n r hkr hr1 hl hs (price1000 s) (by decide +kernel)
        (by cases s <;> decide +kernel)
  · have hs := count_starts hx hy hgap hit miss hi hm
      (fun _ => (card_union_le K R).trans (by omega))
    by_cases m : miss
    · have hk := hden.resolve_right (not_not.mpr m)
      by_cases h : hit <;> simp only [m,h,if_true,if_false] at hs ⊢ <;>
        exact pay s K R hr n r hkr hr1 hk hs (price291 s) (by decide +kernel)
          (by cases s <;> decide +kernel)
    · by_cases h : hit <;> simp only [m,h,if_true,if_false] at hs ⊢ <;>
        exact pay s K R hr n r hkr hr1 (Nat.zero_le _) hs (price0 s) (by decide +kernel)
          (by cases s <;> decide +kernel)

def Hit (H : Finset C) (c1 c2 c3 c4 : C) :=
  c1 ∈ H ∨ c2 ∈ H ∨ c3 ∈ H ∨ c4 ∈ H

def formQ (a : C → ℚ) (c1 c2 c3 c4 c : C) :=
  cutB U a c + 5 * (forcedB U a [] c1 + forcedB U a [c1] c2 +
    forcedB U a [c1,c2] c3 + forcedB U a [c1,c2,c3] c4)

theorem line_price (hr : R.card ≤ 2) (hkr : K.card ≤ n+r) (hr1 : 1 ≤ r)
    {x : C} (hx : x ∈ K ∪ R) (hy : x+2 ∈ K ∪ R)
    (miss : Prop) [Decidable miss] (hden : 291 ≤ K.card ∨ ¬ miss) (hm : miss → x+1 ∉ K ∪ R ∧ x-1 ∉ K ∪ R)
    (c1 c2 c3 c4 : C) (hf : Far x c1 ∧ Far x c2 ∧ Far x c3 ∧ Far x c4)
    (a : C → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ A s K R i) :
    ∃ c, min (6 * cutB U a c) (formQ a c1 c2 c3 c4 c) ≤
      (if miss then 1 else 6) * budget s n r := by
  classical
  by_cases hg : ∃ z, z ∉ K ∪ R
  · have hi : Hit (K ∪ R) c1 c2 c3 c4 → ∃ c ∈ K ∪ R, Far x c := by
      rintro (h|h|h|h)
      · exact ⟨_,h,hf.1⟩
      · exact ⟨_,h,hf.2.1⟩
      · exact ⟨_,h,hf.2.2.1⟩
      · exact ⟨_,h,hf.2.2.2⟩
    have hp := gap_price s K R n r hr hkr hr1 hx hy hg _ miss hden hi hm
    obtain ⟨z,hz⟩ := hg
    have hc := (cut_bound s K R ha hb (z+1)).1
    simp only [add_sub_cancel_right, cost, decide_eq_true_eq, if_neg hz] at hc
    refine ⟨z+1, ?_⟩
    by_cases h : Hit (K ∪ R) c1 c2 c3 c4
    · rw [if_pos h] at hp
      exact (min_le_left _ _).trans (by linarith)
    · rw [if_neg h] at hp
      simp only [Hit, not_or] at h
      apply (min_le_right _ _).trans
      unfold formQ
      have hu := forced_bound s K R ha hb
      linarith [hu [] c1 h.1, hu [c1] c2 h.2.1, hu [c1,c2] c3 h.2.2.1,
        hu [c1,c2,c3] c4 h.2.2.2]
  · push Not at hg
    have hcard : (K ∪ R).card = 2049 := by
      rw [show K ∪ R = univ from eq_univ_of_forall hg]; simp
    have hlarge : 2047 ≤ K.card := by have := card_union_le K R; omega
    have hp : (16.2:ℚ) * P s K R ≤ 6 * budget s n r :=
      pay s K R hr n r hkr hr1 hlarge (Nat.zero_le _) (price2047 s) (by decide +kernel)
        (by cases s <;> decide +kernel)
    have hc := (cut_bound s K R ha hb 0).1
    simp only [cost, decide_eq_true_eq, if_pos (hg _)] at hc
    rw [if_neg (show ¬ miss from fun m => (hm m).1 (hg _))]
    exact ⟨0,(min_le_left _ _).trans (by linarith)⟩

set_option exponentiation.threshold 10000

/-- With fewer than two roots, option A suffices even when the window is hit. -/
theorem few_price (hr : R.card ≤ 1) (hkr : K.card ≤ n+r) (hr1 : 1 ≤ r)
    (hne : K.Nonempty) (miss : Prop) [Decidable miss] (hden : 291 ≤ K.card ∨ ¬ miss)
    (hm : miss → ∀ x ∈ R, x+1 ∉ K ∪ R ∧ x-1 ∉ K ∪ R)
    (c1 c2 c3 c4 : C) (a : C → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ A s K R i) :
    ∃ c, min (6 * cutB U a c) (formQ a c1 c2 c3 c4 c) ≤
      (if miss then 1 else 6) * budget s n r := by
  classical
  by_cases hg : ∃ z, z ∉ K ∪ R
  · have hs := one_start (H := K ∪ R) (hne.mono subset_union_left) hg
    have hp : 6.06 * P s K R ≤ (if miss then 1 else 6) * budget s n r := by
      by_cases m : miss
      · rw [if_pos m]
        have hk := hden.resolve_right (not_not.mpr m)
        by_cases hR : R.Nonempty
        · obtain ⟨x,hx⟩ := hR
          have hs2 := isolated_starts (mem_union_right K hx)
            ((show 2 ≤ K.card by omega).trans (card_le_card subset_union_left))
            (hm m x hx).2 (hm m x hx).1
          exact pay_small s K R hr n r hkr hr1 hk hs2 (by decide +kernel) (by cases s <;> decide +kernel)
        · have hr0 : R.card ≤ 0 := by rw [not_nonempty_iff_eq_empty.mp hR]; simp
          exact pay_small s K R hr0 n r hkr hr1 hk hs (by decide +kernel) (by cases s <;> decide +kernel)
      · rw [if_neg m]
        exact pay_small s K R hr n r hkr hr1 (Nat.zero_le _) hs (by decide +kernel)
          (by cases s <;> decide +kernel)
    obtain ⟨z,hz⟩ := hg
    have hc := (cut_bound s K R ha hb (z+1)).1
    simp only [add_sub_cancel_right, cost, decide_eq_true_eq, if_neg hz] at hc
    exact ⟨z+1,(min_le_left _ _).trans (by linarith)⟩
  · push Not at hg
    have hcard : (K ∪ R).card = 2049 := by
      rw [show K ∪ R = univ from eq_univ_of_forall hg]; simp
    have hlarge : 2047 ≤ K.card := by have := card_union_le K R; omega
    have hp : (16.2:ℚ) * P s K R ≤ (if miss then 1 else 6) * budget s n r := by
      by_cases m : miss
      · have hr0 : R.card ≤ 0 := by
          have he : R = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => (hm m x hx).1 (hg _))
          simp [he]
        rw [if_pos m]
        exact pay_small s K R hr0 n r hkr hr1 hlarge (Nat.zero_le _) (by decide +kernel)
          (by cases s <;> decide +kernel)
      · rw [if_neg m]
        exact pay s K R (by omega) n r hkr hr1 hlarge (Nat.zero_le _) (price2047 s)
          (by decide +kernel) (by cases s <;> decide +kernel)
    have hc := (cut_bound s K R ha hb 0).1
    simp only [cost, decide_eq_true_eq, if_pos (hg _)] at hc
    refine ⟨0,(min_le_left _ _).trans ?_⟩
    linarith

end
end Dense
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
