import Uniform2754PairedLowRun17Done
import Uniform2754OrdinaryComputed
import Uniform2754PairedHighIntegrated
import Uniform2754HeaderLedger
import Uniform2754Ledger

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
open Contacts Batch Uniform2754.PairedLow Uniform2754.PairedHigh Draw2754
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 24000

/-- The actual price hypotheses left after certifying both broad cases. -/
structure Screened (lo hi : ℚ) : Prop where
  low : RaisedChecks
  high : Uniform2754.PairedHigh.Budget.SliceChecks false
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
  · have u := within109 h.high
    rw [scaleBill] at u
    unfold charge
    rwa [←mul_assoc]

theorem screenedFits {lo hi : ℚ} (h : Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731) :
    Fits (140833386/10^5-(277+(151/138*lo-3089)+(151/138*hi-1136)+23)) := by
  apply flexible
  · have t := screenedPrices h
    rw [show (2510:ℚ)+277=2787 by norm_num,show 3089+(151/138*lo-3089)=151/138*lo by ring,show 1136+(151/138*hi-1136)=151/138*hi by ring,
      show (86:ℚ)+23=109 by norm_num]
    exact t
  · linarith only [low]
  · linarith only [high]

theorem combinedScreened {lo hi : ℚ} (h : Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731) :
    adjustedRegular + heavyCost + (538527079/10^5-151/138*(lo+hi)) ≤ Draw2754.cap := by
  have a := (reprice (screenedFits h low high)).1
  unfold Draw2754.gain at a
  linarith only [a]

theorem forecastScreened (h : Screened 2823 1116) :
    adjustedRegular + heavyCost + 107427079/10^5 ≤ Draw2754.cap := by
  have a := combinedScreened h (by decide +kernel) (by decide +kernel)
  linarith only [a]

theorem fallbackScreened (h : Screened 3318 1531) :
    adjustedRegular + heavyCost + 79 ≤ Draw2754.cap := by
  have a := combinedScreened h (by decide +kernel) (by decide +kernel)
  linarith only [a]

theorem screenedTotal (choose : Ordinary2754.Guide) {x y deep : ℚ}
    (four : tableCost (Ordinary2754.fourLayers (Ordinary2754.computed choose)) ≤ x/10^6)
    (other : tableCost Ordinary2754.otherLayers ≤ y/10^6)
    (d : largeBill (during deepRate) ≤ deep/10^6)
    (l : ∀ q,7≤q → q≤28 → q ≠ 17 → ReplayBound q)
    (h : Uniform2754.PairedHigh.Budget.SliceChecks false)
    (ordinaryLimit : x+y ≤ 4980) (deepLimit : deep ≤ 2731) :
    adjustedRegular + heavyCost + (538527079/10^5-151/138*(x+y+deep)) ≤ Draw2754.cap := by
  refine combinedScreened ⟨?_,h,Ordinary2754.pooled _ (Ordinary2754.computedPrices choose) four other,d⟩
    ordinaryLimit deepLimit
  intro q lo hi
  by_cases a : q=17
  · subst q; exact replay17
  exact l q lo hi a

#print axioms screenedTotal
#print axioms fallbackScreened
#print axioms combinedScreened
#print axioms forecastScreened
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754
