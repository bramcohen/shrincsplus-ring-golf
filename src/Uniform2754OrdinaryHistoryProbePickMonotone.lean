import Uniform2754OrdinaryHistoryProbePickAccepted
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

theorem scoreMono (rule : ℕ → ℕ → Move) (n h k : ℕ) (g f : Scored H → ℚ)
    (le : ∀ a,g a ≤ f a) :
    scoreQuote rule n h k g ≤ scoreQuote rule n h k f := by
  induction n generalizing h k g f with
  | zero => exact le _
  | succ n ih =>
    rw [scoreQuote,scoreQuote]
    by_cases b : k=0
    · rw [if_pos b,if_pos b];exact le _
    rw [if_neg b,if_neg b]
    cases rule h k with
    | stop => exact le _
    | draw =>
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact ih _ _ _ _ (fun a => le _)
    | split c =>
      dsimp only
      split
      · apply sum_le_sum
        intro m _
        apply div_le_div_of_nonneg_right _ (by positivity)
        split
        · exact le _
        exact ih _ _ _ _ (fun a => le _)
      exact le _

#print axioms scoreMono
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
