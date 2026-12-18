import Uniform2754OrdinaryHistoryProbePickScore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

def scoreQuote (rule : ℕ → ℕ → Move) :
    ℕ → ℕ → ℕ → (Scored H → ℚ) → ℚ
  | 0,_,_,g => g noneScored
  | n+1,h,k,g =>
    if k=0 then g noneScored else
    match rule h k with
    | .stop => g noneScored
    | .draw =>
      ∑ v ∈ levels.filter (fun j => 0 < j ∧ j ≤ h),((min v k : ℕ):ℚ)/k *
        scoreQuote rule n h (k-v) (fun d => g (pushScores Unit v d))
    | .split c =>
      if k ≤ c*h then
        ∑ m ∈ range (c+1),
          (if k ≤ m*h then g (pushScores (Fin m) h noneScored) else
           scoreQuote rule n (lower h) (k-m*h) (fun d => g (pushScores (Fin m) h d)))
           / m.factorial
      else g noneScored

theorem linearQuote {Y : Type} (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (s : Finset Y) (g : Y → Scored H → ℚ) :
    scoreQuote rule n h k (fun d => ∑ i ∈ s,g i d) =
      ∑ i ∈ s,scoreQuote rule n h k (g i) := by
  induction n generalizing h k g with
  | zero => simp only [scoreQuote]
  | succ n ih =>
    simp only [scoreQuote]
    by_cases e : k=0
    · simp only [if_pos e]
    simp only [if_neg e]
    cases rule h k with
    | stop => rfl
    | draw =>
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [←mul_sum]
      exact congrArg (_ * ·) (ih _ _ (fun i d => g i (pushScores Unit v d)))
    | split c =>
      by_cases room : k ≤ c*h
      · simp only [if_pos room]
        conv_rhs => rw [sum_comm]
        apply sum_congr rfl
        intro m _
        rw [←sum_div]
        by_cases p : k ≤ m*h
        · simp only [if_pos p]
        simp only [if_neg p]
        exact congrArg (· / (m.factorial:ℚ))
          (ih _ _ (fun i d => g i (pushScores (Fin m) h d)))
      simp only [if_neg room]

#print axioms linearQuote
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
