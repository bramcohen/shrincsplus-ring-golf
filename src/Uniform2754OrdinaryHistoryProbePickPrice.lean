import Uniform2754OrdinaryHistoryProbePickQuote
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

variable (rule : ℕ → ℕ → Move) (B : Tip H)

theorem orderedTree (n h k : ℕ) (S V : Finset H) (s : H → ℕ) :
    priceTree rule B n h S k V s =
    scoreQuote rule n h k (groupedTip B S V s) := by
  induction n generalizing h k S V s with
  | zero => rw [priceTree,scoreQuote,stopTip]
  | succ n ih =>
    rw [priceTree,scoreQuote]
    by_cases empty : k=0
    · rw [if_pos empty,if_pos empty,stopTip]
    rw [if_neg empty,if_neg empty]
    cases rule h k with
    | stop => exact (stopTip _ _ _ _).symm
    | draw =>
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [←mul_sum]
      simp_rw [pushScoresTip,pinSum,rangePin,sdiff_singleton_eq_erase,union_singleton,
        linearQuote,ih]
    | split c =>
      by_cases enough : k ≤ c*h
      · simp only [if_pos enough]
        rw [splitSets S c (fun U => if k ≤ U.card*h then B (V ∪ U) (record s U h)
          else priceTree rule B n (lower h) (S \ U) (k-U.card*h) (V ∪ U) (record s U h))]
        apply sum_congr rfl
        intro t _
        have cnt (v : Fin t ↪ H) : (univ.image v).card=t := by
          rw [card_image_of_injective _ v.injective,card_univ,Fintype.card_fin]
        rw [←sum_filter]
        by_cases e : k ≤ t*h
        · simp only [cnt,if_pos e,pushScoresTip,stopTip]
          all_goals rfl
        simp only [cnt,if_neg e,pushScoresTip,linearQuote,ih]
        all_goals rfl
      simp only [if_neg enough,stopTip]

#print axioms orderedTree
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
