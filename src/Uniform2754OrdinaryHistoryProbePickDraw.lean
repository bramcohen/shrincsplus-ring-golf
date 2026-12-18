import Uniform2754OrdinaryHistoryProbePickSplit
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

variable {J k h : ℕ}
theorem evalDraw (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n : ℕ) (S : Finset H) (f : Wide.History2754.Plan H → ℚ) (pos : k ≠ 0)
    (use : rule h k=.draw) :
    evaluate (run J C rule (n+1) h S k) f =
      ∑ i ∈ S,∑ v ∈ live J C h,((min v k : ℕ):ℚ)/k *
        ∑ p ∈ assign {i} (supportedAt J C v),
          evaluate (run J C rule n h (S.erase i) (k-v)) (fun q => f (attach p q)) := by
  rw [run,if_neg pos,use]
  dsimp only
  rw [evaluate,stackEval]
  apply sum_congr rfl
  intro i _
  rw [one_mul,stackEval]
  apply sum_congr rfl
  intro v _
  apply congrArg (((min v k : ℕ):ℚ)/k * ·)
  change evaluate (join (pick {i} (supportedAt J C v))
    (run J C rule n h (S.erase i) (k-v))) f = _
  rw [evalJoin _ _ {i} (S.erase i) (by simp) (safePick (Subset.refl _)) (safeRun _ _ _ _ _ _ _),
    evalPick]

#print axioms evalDraw
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
