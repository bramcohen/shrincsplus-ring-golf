import Uniform2754ChainRadiusProofJointShiftLightTotal

/-! UNTESTED. Round the four terminal charges together, once per window.
The same fee test covers a continuation and a directly marked start. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open scoped Classical
noncomputable section

namespace Reuse
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Paired.RapidRank
namespace Later
set_option maxHeartbeats 2600000


/-- UNTESTED.  The scale of the load-seven terminal fee: the unit of the terminal table at load seven in units of
`2^-192`.  Its positivity is a data fact (`deckUnit gridUnit i 7 7 = scale * 2^192`, checked once with the units), taken as a
hypothesis so that no kernel evaluation of the unit is needed here. -/
def terminalScale7 (i : Fin 3) : ℕ := deckUnit gridUnit i 7 7 / 2^192

def terminalFee7 (i : Fin 3) (h j : Bool) (w : Window) : ℕ :=
  ((∑ d : Fin 4, fast 5 gridUnit i 7 d h j w) + terminalScale7 i - 1) / terminalScale7 i

private theorem ceil_le_mul_iff (x a B : ℕ) (ha : 0 < a) :
    (x+a-1)/a ≤ B ↔ x ≤ B*a := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ha, Nat.succ_mul]
  omega

theorem terminalFee7_le_iff (i : Fin 3) (hpos : 0 < terminalScale7 i) (h j : Bool) (w : Window) (B : ℕ) :
    terminalFee7 i h j w ≤ B ↔
      (∑ d : Fin 4, fast 5 gridUnit i 7 d h j w) ≤ B * (deckUnit gridUnit i 7 7 / 2^192) :=
  ceil_le_mul_iff _ _ _ hpos

theorem terminalContinuation7_le (i : Fin 3) (hpos : 0 < terminalScale7 i) (h : Bool) (w : Window) (B : ℕ)
    (fee : terminalFee7 i h false w ≤ B) :
    (∑ d : Fin 4, fast 5 gridUnit i 7 d h false w) ≤ B * (deckUnit gridUnit i 7 7 / 2^192) :=
  (terminalFee7_le_iff i hpos h false w B).mp fee

theorem terminalStart7_le (i : Fin 3) (hpos : 0 < terminalScale7 i) (s : Marked) (B : ℕ)
    (fee : terminalFee7 i false true (Paired.Duty.start s) ≤ B) :
    (∑ d : Fin 4, fast 5 gridUnit i 7 d false true (Paired.Duty.start s)) ≤
      B * (deckUnit gridUnit i 7 7 / 2^192) :=
  (terminalFee7_le_iff i hpos false true _ B).mp fee

#print axioms terminalFee7_le_iff
#print axioms terminalContinuation7_le
#print axioms terminalStart7_le
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
