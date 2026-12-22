import Uniform2754CompleteRepeat
import Uniform2754CompleteInvoice
import Uniform2754HighEndpointCensusRow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CompleteInvoice
open Finset Contacts Batch
open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.Link
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

/-- Weighted moments of the true prefix census. The degree is the
number of distinct owners and can differ from the cover size. -/
def moment (i : Fin 25) (j : Fin 44) (k : Fin 3) (d : ℕ) : ℚ :=
  10^6 * Load.commonPrice k (interiorLoad i) *
    censusRow k (Nat.succ_pos (interiorLoad i).val) j.isLt d

/-- Use the terminal-only guard with a row of moment bounds. The same
row serves all cover sizes at a fixed load, date and width. -/
theorem terminalCell (i : Fin 25) (j : Fin 44) (hj : inRange j) (k : Fin 3)
    (m : Fin 8) (T : ℚ) (M : ℕ → ℚ)
    (row : ∀ d ≤ (interiorLoad i).val+1, moment i j k d ≤ T * M d) :
    charge i j k m ≤ reviewProjected T M ((interiorLoad i).val+1) j.val (m.val+4) := by
  have inside : interior j.val := ⟨hj.1,hj.2.trans (by decide)⟩
  have pos := Nat.succ_pos (interiorLoad i).val
  obtain ⟨I,s,v,cover,upper⟩ := massCensus k pos j.isLt
  have a := residualReview inside m (interiorLoad i).isLt s v cover _ upper
  have b := classReview_le (j:=j.val) m.succ (censusRow k pos j.isLt)
    (fun d (_ : d ≤ (interiorLoad i).val+1) => censusRowNN k pos j.isLt d)
  unfold charge
  refine (mul_le_mul_of_nonneg_left (a.trans b) ?_).trans (reviewScale _ T _ M _ row)
  unfold Load.commonPrice Load.common
  positivity

#print axioms terminalCell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.CompleteInvoice
