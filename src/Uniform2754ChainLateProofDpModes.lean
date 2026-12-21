import Uniform2754ChainLateProofPairMean
import Uniform2754ChainLateProofDpFull

/-! Average the pending directions into precisely the modes in stepOp. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
open CensusDp

def modeSum (pending rebate : Bool) (f : ℕ → ℚ) :=
  ∑ mode ∈ range (if pending then 3 else 1),
    (if pending then pairWeight rebate mode else 1) * f mode

theorem mode_mean (a rebate pending : Bool) (f : ℕ → ℚ) :
    (if pending then avg (fun c => avg (fun d =>
      avg (pairCost a rebate (fun i => f i.val) c d))) else f 0) =
    modeSum pending rebate f := by
  cases pending
  · simp [modeSum]
  · rw [if_pos rfl,pairMean]
    simp only [modeSum,if_true,sum_range_succ,sum_range_zero,zero_add]
    cases rebate <;> norm_num [pairWeight] <;> ring

theorem mode_total (pending rebate : Bool) :
    modeSum pending rebate (fun _ => 1) =
      if pending then (if rebate then 5/4 else 9/2) else 1 := by
  cases pending <;> cases rebate <;>
    norm_num [modeSum,pairWeight,sum_range_succ]

theorem terminal_weight (j : ℕ) (h : Hist) :
    finalWeight j h = (1:ℚ)/2^h.live *
      (if h.pending then (if rebated j (j/4*4) j h.flags then 5/4 else 9/2) else 1) := by
  rw [←mode_total]
  simp only [finalWeight,modeSum,mul_one,mul_sum]

#print axioms mode_mean
#print axioms terminal_weight
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
