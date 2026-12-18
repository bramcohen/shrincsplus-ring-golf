import Uniform2754OrdinaryHistoryProbePickPopulation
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

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)


theorem unitQuote (rule : ℕ → ℕ → Move) (n h k : ℕ) (g : Scored H → ℚ) (c : ℚ) :
    scoreQuote rule n h k (fun a => g a / c) = scoreQuote rule n h k g / c := by
  induction n generalizing h k g with
  | zero => rfl
  | succ n ih =>
    simp only [scoreQuote]
    by_cases e : k=0
    · simp only [if_pos e]
    simp only [if_neg e]
    cases rule h k with
    | stop => rfl
    | draw =>
      rw [sum_div]
      apply sum_congr rfl
      intro v _
      rw [ih _ _ (fun d => g (pushScores Unit v d)),mul_div_assoc]
    | split z =>
      by_cases room : k ≤ z*h
      · simp only [if_pos room]
        rw [sum_div]
        apply sum_congr rfl
        intro m _
        by_cases p : k ≤ m*h
        · simp only [if_pos p]
          ring
        simp only [if_neg p]
        rw [ih _ _ (fun d => g (pushScores (Fin m) h d))]
        ring
      simp only [if_neg room]

theorem meanQuote {Y : Type} [Fintype Y] (rule : ℕ → ℕ → Move) (n h k : ℕ)
    (g : Y → Scored H → ℚ) :
    scoreQuote rule n h k (fun a => avg (fun x => g x a)) =
      avg (fun x => scoreQuote rule n h k (g x)) := by
  unfold avg
  rw [unitQuote rule n h k (fun a => ∑ x,g x a),linearQuote rule n h k _ g]

theorem meanTip {Y : Type} [Fintype Y] (B : Y → Terminal H) (S : Finset H) (a : Scored H) :
    plainTip (fun y V s => avg (fun x => B x y V s)) S a = avg (fun x => plainTip (B x) S a) ∧
    rootTip (fun y V s => avg (fun x => B x y V s)) S a = avg (fun x => rootTip (B x) S a) := by
  unfold plainTip rootTip avg
  constructor <;> rw [←sum_div,sum_comm]

#print axioms meanQuote
end Seam.Assignment

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)


theorem meanNumerical {Y : Type} [Fintype Y] (B : Y → Terminal H)
    (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run) (s : Selection) :
    numerical q z d r b s (fun y V t => avg (fun x => B x y V t)) =
      avg (fun x => numerical q z d r b s (B x)) := by
  let S := common r b
  have n := funext (fun a => (meanTip B S a).1)
  have f := funext (fun a => (meanTip B S a).2)
  simp_rw [contestPrice]
  rw [n,f]
  unfold contest
  dsimp only
  rw [meanQuote _ _ _ _ (fun x => plainTip (B x) S),
      meanQuote _ _ _ _ (fun x => rootTip (B x) S)]
  unfold avg
  rw [sum_add_distrib,add_div]

#print axioms meanNumerical
end Seam.Assignment

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)



open PhysicalRanks
variable {X : Type} [DecidableEq X]
    (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (m : Paired.Mask) (s : Selection)
    (p : X → Path) (w : Path) (Z : H → Finset X)


theorem pricedPopulation (R : Finset (H → X)) (sub : R ⊆ Fintype.piFinset Z)
    (prior : ∀ i,before (r i) d) (hq : Fintype.card H ≤ q) (valid : Wave.valid q z)
    (hx : ∀ a ∈ R,∀ j,Choice.Matches (p (a j)) w 28 (r j))
    (hy : ∀ a ∈ R,∀ j,Models (p (a j)) w 32 (b j)) :
    (∑ a ∈ R,Witness.verifiedSuffix d w m (p ∘ a)) ≤
      avg fun x : Row H 8 => contest q z d r s
        (fun a => menuTotal q z d r b m x s (leftJob (fullBid d p w Z) a))
        (fun a => menuTotal q z d r b m x s (rightJob (fullBid d p w Z) a)) := by
  refine (finePopulation q z d r b m s p w Z R sub prior hq valid hx hy).trans ?_
  unfold quoted
  rw [meanNumerical (fun x => auction q z d r b m x s (fullBid d p w Z))]
  simp_rw [auctionPrice]
  all_goals exact le_rfl

#print axioms pricedPopulation
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
