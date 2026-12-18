import Uniform2754OrdinaryHistoryProbePickChunks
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

theorem indexPolicy (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h : ℕ) (S : Finset H) (k : ℕ) (f : Gain H) :
    ordered J C rule n h S k f = stages J C rule n h k (actual S f) := by
  induction n generalizing h S k f with
  | zero => exact (nothing S f).symm
  | succ n ih =>
    rw [ordered,stages]
    by_cases p : k=0
    · rw [if_pos p,if_pos p,nothing]
    rw [if_neg p,if_neg p]
    cases rule h k with
    | stop => exact (nothing S f).symm
    | draw =>
      dsimp only
      rw [sum_comm]
      apply sum_congr rfl
      intro v _
      rw [←mul_sum,drawTerms]
      simp_rw [ih]
    | split c =>
      dsimp only
      by_cases b : k ≤ c*h
      · rw [if_pos b,if_pos b]
        apply sum_congr rfl
        intro m _
        apply congrArg (· / (m.factorial:ℚ))
        by_cases h0 : k ≤ m*h
        · simp only [if_pos h0,splitEnd]
        simp only [if_neg h0,splitTerms,ih]
      rw [if_neg b,if_neg b,nothing]

theorem compiled (J : ℕ) (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n h : ℕ) (S : Finset H) (k : ℕ) (f : Gain H) :
    evaluate (run J C rule n h S k) f = stages J C rule n h k (actual S f) :=
  (policy _ _ _ _ _ _ _ _).trans (indexPolicy _ _ _ _ _ _ _ _)

#print axioms compiled
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
