import Uniform2754ChainPhysicalInvoiceWarm
import Uniform2754ReplayWide
import Uniform2754ReplayVerified23
set_option autoImplicit false

/-- The warm batched targets (warm 958.920) on the ten-load route: the low total is 4984.731, above the old
cap 4980 and inside the cap 5000 of `replayFitsWide`; the pool is `138/151 * (19453.84271 - 12816.44148)`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem warmTotalLe : warmTargets.total ≤ 4984731/1000 := by decide +kernel
theorem warmDeepEq : warmDeep = 1012982/1000 := rfl

theorem warmTenFit (h : Inputs warmTargets)
    (deep : largeBill (during deepRate) ≤ warmDeep / 10^6) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  have ready : Ledger2754.ClosedHigh.Screened warmTargets.total warmDeep :=
    ⟨Reentry.Uniform2754.PairedLow.verified,
      physicalLow warmTargets h.three h.complete h.incomplete h.late h.retained,deep⟩
  have low : warmTargets.total ≤ 5000 := by
    linarith only [warmTotalLe]
  have high : warmDeep ≤ 2731 := by
    rw [warmDeepEq]; norm_num
  refine ⟨_, Ledger2754.ClosedHigh.replayFitsWide Policy.route23 Policy.tenPrice.1 ready low high, ?_⟩
  rw [warmDeepEq]
  linarith only [warmTotalLe]

#print axioms warmTenFit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
