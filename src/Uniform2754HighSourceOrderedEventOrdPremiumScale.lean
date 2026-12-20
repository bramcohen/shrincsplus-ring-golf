import Uniform2754HighSourceOrderedEventOrdPremiumMissing

/-! The cutoff multiplier is used once, on the first block containing
a Q day. A gapped active set can have a larger charge than a suffix. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def cutoffCell (u j : ℕ) : Prop :=
  (u = 16 ∧ (j = 4 ∨ j = 5)) ∨ (u = 32 ∧ (j = 3 ∨ j = 4)) ∨ (u = 64 ∧ j = 3)

def firstQ (j : ℕ) := (j + 1) / 4

def suffixDays (R : Finset (Fin 4)) : Prop := ∀ i ∈ R, ∀ j, i ≤ j → j ∈ R

def blockScale (u j b : ℕ) (R : Finset (Fin 4)) : ℚ :=
  if cutoffCell u j ∧ b = firstQ j then
    if suffixDays R then 2 else 4
  else 1

theorem scale_pos (u j b : ℕ) (R : Finset (Fin 4)) : 1 ≤ blockScale u j b R := by
  unfold blockScale
  split_ifs <;> norm_num

theorem scale_all (u j : ℕ) (B : Finset ℕ) (R : ℕ → Finset (Fin 4)) :
    ∏ b ∈ B, blockScale u j b (R b) ≤
      if cutoffCell u j then (if suffixDays (R (firstQ j)) then (2:ℚ) else 4) else 1 := by
  by_cases h : firstQ j ∈ B
  · rw [prod_eq_single_of_mem _ h]
    · simp [blockScale]
    · intro b _ hb
      simp [blockScale,hb]
  · have he : ∏ b ∈ B, blockScale u j b (R b) = 1 := by
      apply prod_eq_one
      intro b hb
      have hn : b ≠ firstQ j := by rintro rfl; exact h hb
      simp [blockScale,hn]
    rw [he]
    split_ifs <;> norm_num

theorem cutoff_start {u j : ℕ} (h : cutoffCell u j) : firstQ j = 1 := by
  unfold cutoffCell at h
  unfold firstQ
  omega

#print axioms scale_all
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
