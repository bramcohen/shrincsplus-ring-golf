import Uniform2754OrdinaryHistoryProbePickScore
import Uniform2754OrdinaryHistoryCallFold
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

def scoreOutput : CallFold.Output (Scored H) :=
  ⟨noneScored, fun v => pushScores Unit v, fun m h => pushScores (Fin m) h noneScored,
    fun m h => pushScores (Fin m) h⟩

theorem scoreQuote_eq_callFold (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (g : Scored H → ℚ) :
    scoreQuote rule n h k g =
      CallFold.eval scoreOutput (fun h => levels.filter (fun j => 0 < j ∧ j ≤ h))
        lower rule n h k g := by
  induction n generalizing h k g with
  | zero => rfl
  | succ n ih => simp only [scoreQuote, CallFold.eval, scoreOutput, ih]

#print axioms scoreQuote_eq_callFold

theorem linearQuote {Y : Type} (rule : ℕ → ℕ → Move)
    (n h k : ℕ) (s : Finset Y) (g : Y → Scored H → ℚ) :
    scoreQuote rule n h k (fun d => ∑ i ∈ s,g i d) =
      ∑ i ∈ s,scoreQuote rule n h k (g i) := by
  simp only [scoreQuote_eq_callFold]
  exact CallFold.linear _ _ _ _ _ _ _ _ _

#print axioms linearQuote
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
