import Uniform2754OrdinaryHistoryProbePickJoin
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

variable {S : Finset H} {J k h c : ℕ}

theorem evalSplit (C : Finset Wide.Ticket) (rule : ℕ → ℕ → Move)
    (n : ℕ) (S : Finset H) (f : Wide.History2754.Plan H → ℚ) (pos : k ≠ 0)
    (use : rule h k=.split c) (room : k ≤ c*h) :
    evaluate (run J C rule (n+1) h S k) f =
      ∑ m ∈ range (c+1), (∑ v : Fin m ↪ H,
        let U := univ.image v
        if U ⊆ S then ∑ p ∈ assign U (supportedAt J C h),
          if k ≤ U.card*h then f p else
          evaluate (run J C rule n (belowHeight J C h) (S \ U) (k-U.card*h))
            (fun q => f (attach p q))
        else 0) / m.factorial := by
  rw [run,if_neg pos,use]
  dsimp only
  rw [if_pos room,evaluate,stackEval]
  simp only [one_mul]
  rw [splitSets]
  apply sum_congr rfl
  intro m _
  apply congrArg (· / (m.factorial:ℚ))
  apply sum_congr rfl
  intro v _
  let U := univ.image v
  split
  · have dis : Disjoint U (S \ U) := disjoint_left.mpr (fun i h l => (mem_sdiff.mp l).2 h)
    let B := if k ≤ U.card*h then (unit : Bundle H)
      else run J C rule n (belowHeight J C h) (S \ U) (k-U.card*h)
    have ok : safe B (S \ U) := by
      unfold B;split
      · exact safeUnit
      exact safeRun _ _ _ _ _ _ _
    change evaluate (join (pick U (supportedAt J C h)) B) f = _
    rw [evalJoin _ B _ _ dis (safePick (Subset.refl _)) ok,evalPick]
    apply sum_congr rfl
    intro p hp
    unfold B
    split
    · rw [evalUnit,show attach p (fun _ => none)=p from by
        funext i;unfold attach;cases p i <;> rfl]
    rfl
  rfl

#print axioms evalSplit
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
