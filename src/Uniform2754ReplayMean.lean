import Uniform2754ReplayCore
import Uniform2754ScreenedCore
import Uniform2754HeaderLedger
import Uniform2754Tail
import Alias29Balance
set_option autoImplicit false

/- `replayFitsWide` without `Policy.mixed`, `selectedPlan` and `fullTable`: the mean limit comes from the
   replayed tables and the rows outside the set from the `Legacy` hypothesis. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754.ClosedHigh
open Contacts Batch Draw2754
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

theorem replayFitsMean {lo hi direct : ℚ} {use : Fin 28 → Bool}
    (ok : Policy.replayOK use) (leg : Policy.Legacy use)
    (price : charge (tableCost (Policy.replayPrice use false)) ≤ direct)
    (mean : charge (tableCost (Policy.replayPrice use true)) ≤ 3107874138/10^5)
    (h : Screened lo hi) (low : lo ≤ 5000) (high : hi ≤ 2731) :
    Fits (538527079/10^5-151/138*(lo+hi)+(1406857192/10^5-direct)-Draw2754.gain) := by
  obtain ⟨pair,ordinary,deep,both⟩ := screenedPrices h
  have b := mono (tableDirect (Policy.replayCertifiedL use ok leg))
  have m := mono (tableFirst (Policy.replayCertifiedL use ok leg))
  rw [lowSplit] at b m
  have fresh := (mono (Policy.replayTablesL use ok leg).2).trans price
  have fm := (mono (Policy.replayTablesL use ok leg).1).trans mean
  have t := Tail2754.scaled
  rw [coreSplit] at t
  refine ⟨?_,?_,?_⟩
  · unfold charge Uniform2754.scale at pair ordinary deep both b fresh
    unfold regularCost heavyCost charge External.reserve Uniform2754.scale Uniform2754.pad Draw2754.gain
    linarith only [pair,ordinary,deep,both,b,t,fresh]
  · unfold charge Uniform2754.scale at pair ordinary m fm
    unfold charge Uniform2754.scale
    linarith only [pair,ordinary,m,fm,low]
  · unfold charge Uniform2754.scale at deep both
    unfold heavyCost charge Uniform2754.scale Uniform2754.pad
    linarith only [deep,both,t,high]

#print axioms replayFitsMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2754.ClosedHigh
