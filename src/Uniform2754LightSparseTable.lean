import Uniform2754LightTableWindows
import Uniform2754LightSparseDot
import Uniform2754LightVDenPos
import Uniform2754LightAutoUnits

/-! UNTESTED. The split traversal skips inactive prices. Its rounded
quotient supplies the bound for one width, including at zero mass. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling (ceil_mul_ge)
noncomputable section
set_option maxHeartbeats 2400000

def sparseTable (depth : ℕ) (i : Fin 3) (q : ℕ) (w : Window) (T : ℕ → ℕ) :=
  splitDigits (Paired.Duty.RefinedGate.capBase w (Event.width i) 7 q)
    (fun x digit => if w.k+w.x+x%(q+1)+x/(q+1) ≤ q then
      lanePay digit (fun _ => T x) else 0) depth ((q+1)^2)
    (Paired.Duty.RefinedGate.capCode w (Event.width i) 7 q) 0

theorem sparseTable_eq (depth : ℕ) (i : Fin 3) (q : ℕ) (w : Window) (T : ℕ → ℕ) :
    sparseTable depth i q w T = tableLoop i q w T := by
  unfold sparseTable
  rw [splitDigits_eq]
  · simp only [consumeDigits_eq, Nat.zero_add, lanePay_eq, tableLoop_eq, digitArrival]
  · intro x; simp [lanePay]

def tableDigit (depth : ℕ) (i : Fin 3) (q : ℕ) (w : Window) (T : ℕ → ℕ) :=
  let D := vDen gridUnit q w (q-w.k-w.x) 0
  (2^144 * sparseTable depth i q w T + D - 1) / D

theorem digitRows_of_tableDigit {depth : ℕ} {i : Fin 3} {q : ℕ} {inc fst : Bool}
    {w : Window} {T : ℕ → ℕ} {L : ℕ} (ok : TableBound i q inc fst w T)
    (paid : tableDigit depth i q w T ≤ L) : DigitRows i q inc fst w L := by
  refine digitRows_of_table i q inc fst w L T ok ?_
  rw [← tableLoop_eq, ← sparseTable_eq depth]
  exact (ceil_mul_ge _ _ (vDen_pos q w (q-w.k-w.x) 0)).trans (Nat.mul_le_mul_right _ paid)

#print axioms sparseTable_eq
#print axioms digitRows_of_tableDigit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
