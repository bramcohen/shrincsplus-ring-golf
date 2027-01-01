import Uniform2754Limited
import Uniform2754OrdinaryHistoryOmitWhole
import Uniform2754PairedLowWidthRun19DoneClosed2752
import Uniform2754PairedLowWidthRun20DoneClosed2752
import Uniform2754PairedLowWidthRun21DoneClosed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754.ClosedHigh
open Contacts Batch Uniform2754.PairedLow Uniform2754.PairedHigh Draw2754
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 24000

def LastSix := ∀ q ∈ ([22,23,24,25,26,27] : List ℕ), ReplayBound q

theorem through21 (l : LastSix) : RaisedChecks := by
  apply outstanding
  intro q h
  rcases List.mem_cons.mp h with rfl | h
  · exact replay19
  rcases List.mem_cons.mp h with rfl | h
  · exact replay20
  rcases List.mem_cons.mp h with rfl | h
  · exact replay21
  exact l q h

theorem retainedTotal (choose : Ordinary2754.Guide) {x y deep : ℚ}
    (four : tableCost (Ordinary2754.keptLayers (Ordinary2754.bucketComputed choose) 26) ≤ x/10^6)
    (other : tableCost Ordinary2754.otherLayers ≤ y/10^6)
    (d : largeBill (during deepRate) ≤ deep/10^6) (l : LastSix)
    (ordinaryLimit : x+y+123/1000 ≤ 4980) (deepLimit : deep ≤ 2731) :
    adjustedRegular + heavyCost + (538527079/10^5-151/138*(x+y+123/1000+deep)) ≤ Draw2754.cap :=
  combinedScreened ⟨through21 l,Ordinary2754.retained26 choose four other,d⟩
    ordinaryLimit deepLimit

/-- Sufficient forecast prices. Neither table estimate is proved by this arithmetic. -/
theorem forecast26 (choose : Ordinary2754.Guide)
    (four : tableCost (Ordinary2754.keptLayers (Ordinary2754.bucketComputed choose) 26) ≤ (151401/100)/10^6)
    (other : tableCost Ordinary2754.otherLayers ≤ (223761/100)/10^6)
    (d : largeBill (during deepRate) ≤ 1116/10^6) (l : LastSix) :
    adjustedRegular + heavyCost + 5897/100 ≤ Draw2754.cap := by
  have h := retainedTotal choose four other d l (by norm_num) (by norm_num)
  linarith only [h]

#print axioms retainedTotal
#print axioms forecast26
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754.ClosedHigh
