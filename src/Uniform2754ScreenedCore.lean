import Uniform2754LedgerCore
import Uniform2754PairedHighDuoSchedule
import Uniform2754PairedHighIntegrated
import Uniform2754PairedLowRun17Done
import Uniform2754PairedLowRun7Done
import Uniform2754PairedLowRun8Done
import Uniform2754PairedLowRun9Done
import Uniform2754PairedLowRun10Done
import Uniform2754PairedLowRun28Done
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
open Contacts Batch Uniform2754.PairedLow Uniform2754.PairedHigh
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

namespace ClosedHigh
structure Screened (lo hi : ℚ) : Prop where
  low : RaisedChecks
  ordinary : smallBill deepRate ≤ lo / 10^6
  deep : largeBill (during deepRate) ≤ hi / 10^6

theorem screenedPrices {lo hi : ℚ} (h : Screened lo hi) :
    Prices 2787 (151/138*lo) (151/138*hi) 109 := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (payRaised h.low).trans (by norm_num)
  · unfold charge Uniform2754.scale
    linarith only [h.ordinary]
  · unfold charge Uniform2754.scale
    linarith only [h.deep]
  · have u := Uniform2754.PairedHigh.Caps.Duo.scheduled109
    rw [scaleBill] at u
    unfold charge
    rwa [←mul_assoc]

#print axioms screenedPrices
end ClosedHigh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
