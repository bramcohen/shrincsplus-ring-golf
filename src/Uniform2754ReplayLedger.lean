import Uniform2754ReplaySet
import Uniform2754RetainedLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754.ClosedHigh
open Contacts Batch Draw2754
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

theorem replayFits {lo hi direct : ℚ} {use : Fin 28 → Bool}
    (ok : Policy.replayOK use)
    (price : charge (tableCost (Policy.replayPrice use false)) ≤ direct)
    (h : Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731) :
    Fits (538527079/10^5-151/138*(lo+hi)+(1406857192/10^5-direct)-Draw2754.gain) := by
  obtain ⟨pair,ordinary,deep,both⟩ := screenedPrices h
  have b := mono (tableDirect (Policy.replayCertified use ok))
  rw [lowSplit] at b
  have old := screenedFits h low high
  have fresh := (mono (Policy.replayTables use ok).2).trans price
  have t := Tail2754.scaled
  rw [coreSplit] at t
  refine ⟨?_,old.2⟩
  unfold charge Uniform2754.scale at pair ordinary deep both b fresh
  unfold regularCost heavyCost charge External.reserve Uniform2754.scale Uniform2754.pad Draw2754.gain
  linarith only [pair,ordinary,deep,both,b,t,fresh]

theorem replayPooled {lo hi direct : ℚ} {use : Fin 28 → Bool}
    (ok : Policy.replayOK use)
    (price : charge (tableCost (Policy.replayPrice use false)) ≤ direct)
    (h : Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731) :
    adjustedRegular + heavyCost +
      (538527079/10^5-151/138*(lo+hi)+(1406857192/10^5-direct)) ≤ Draw2754.cap := by
  have e := (reprice (replayFits ok price h low high)).1
  linarith only [e]

#print axioms replayFits
#print axioms replayPooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754.ClosedHigh
