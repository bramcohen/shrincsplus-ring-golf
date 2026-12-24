import Uniform2754MarginDefs
import Uniform2754Tail
import Alias29Balance
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
open Contacts PhysicalRanks Paths RateAudit Batch _root_.Alias29
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

def charge (x : ℚ) := Uniform2754.scale * (x * 10^6)

structure Prices (p l d v : ℚ) : Prop where
  paired : charge (smallBill pairedRate) ≤ p
  ordinary : charge (smallBill deepRate) ≤ l
  deep : charge (largeBill (during deepRate)) ≤ d
  both : charge (largeBill (during bothRate)) ≤ v

def regularCost := charge (actualGrid.sumFee Load.directFee + External.reserve)
def heavyCost := charge (actualHeavy.pooledCost + 2/10^16) + Uniform2754.pad
def Fits (room : ℚ) : Prop :=
  regularCost + heavyCost + room ≤ 22400 ∧
  charge (actualGrid.sumFee Load.linearFee) ≤ 40000 ∧ heavyCost ≤ 3200

theorem mono {x y : ℚ} (h : x ≤ y) : charge x ≤ charge y := by
  unfold charge Uniform2754.scale
  linarith only [h]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
