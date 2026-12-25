import Uniform2752LedgerCore
set_option autoImplicit false

/-! UNTESTED port of `Uniform2754ScreenedCore`.  Original: `Prices 2787 (151/138*lo) (151/138*hi) 109`.
Parametric: the paired price `p` and both price `v` (2787, 109 on the 2,754 sheet) are hypotheses
(from `payRaised` and `Duo.scheduled109` at 2,754; the 2,752 sheet supplies its own), and 151/138 is `S.scale`.
`Screened` keeps its shape but the raised-checks conjunct is an abstract proposition `Low` (2,754: `RaisedChecks`), so the
PairedLow Done modules (2,754 rate tables) are not imported. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752.ClosedHigh
open Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

structure Screened (S : Sheet) (Low : Prop) (lo hi : ℚ) : Prop where
  low : Low
  ordinary : smallBill deepRate ≤ lo / 10^6
  deep : largeBill (during deepRate) ≤ hi / 10^6

theorem screenedPricesAt (S : Sheet) (hs : 0 ≤ S.scale) {Low : Prop} {lo hi p v : ℚ}
    (h : Screened S Low lo hi)
    (paired : charge S (smallBill pairedRate) ≤ p)
    (both : charge S (largeBill (during bothRate)) ≤ v) :
    Prices S p (S.scale * lo) (S.scale * hi) v := by
  refine ⟨paired, ?_, ?_, both⟩
  · unfold charge
    have e : smallBill deepRate * 10^6 ≤ lo := by linarith only [h.ordinary]
    exact mul_le_mul_of_nonneg_left e hs
  · unfold charge
    have e : largeBill (during deepRate) * 10^6 ≤ hi := by linarith only [h.deep]
    exact mul_le_mul_of_nonneg_left e hs

#print axioms screenedPricesAt
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752.ClosedHigh
