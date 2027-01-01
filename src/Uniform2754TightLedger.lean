import Uniform2754RaisedLedger
import Uniform2754OrdinaryPrecise
import Uniform2754PairedLowWidthRun16DoneClosed2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
open Contacts Batch Uniform2754.PairedLow Uniform2754.PairedHigh Draw2754
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

theorem tightTotal (choose : Ordinary2754.Guide) {x y deep : ℚ}
    (four : tableCost (Ordinary2754.fourLayers (Ordinary2754.tightComputed choose)) ≤ x/10^6)
    (other : tableCost Ordinary2754.otherLayers ≤ y/10^6)
    (d : largeBill (during deepRate) ≤ deep/10^6)
    (l : ∀ q,7≤q → q≤28 → q ≠ 16 → q ≠ 17 → ReplayBound q)
    (h : Uniform2754.PairedHigh.Budget.SliceChecks false)
    (ordinaryLimit : x+y ≤ 4980) (deepLimit : deep ≤ 2731) :
    adjustedRegular + heavyCost + (538527079/10^5-151/138*(x+y+deep)) ≤ Draw2754.cap := by
  refine combinedScreened ⟨?_,h,Ordinary2754.pooled _ (Ordinary2754.tightComputedPrices choose) four other,d⟩
    ordinaryLimit deepLimit
  intro q lo hi
  by_cases a : q=17
  · subst q; exact replay17
  by_cases b : q=16
  · subst q; exact replay16
  exact l q lo hi b a

#print axioms tightTotal

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
