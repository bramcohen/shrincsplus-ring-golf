import Uniform2754ChainBinsNative
import Uniform2754ReplayLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Contacts Batch Ledger2754 Ledger2754.ClosedHigh Draw2754
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

def paid (P : Plan) (j : ℕ) := Ledger2754.charge (tableCost (ledger P j))

theorem charges {P : Plan} (ok : ∀ k i, Receipt (Event.width k) (P k i)) :
    Ledger2754.charge (actualGrid.sumFee Load.linearFee) ≤
      Ledger2754.charge (tableCost repairRate) + paid P 0 ∧
    Ledger2754.charge (actualGrid.sumFee Load.directFee) ≤
      Ledger2754.charge (tableCost repairRate) + paid P 16 := by
  obtain ⟨m,d⟩ := totals P ok
  constructor
  · refine (Ledger2754.mono m).trans_eq ?_
    unfold paid Ledger2754.charge
    ring
  refine (Ledger2754.mono d).trans_eq ?_
  unfold paid Ledger2754.charge
  ring

theorem replayFits {lo hi direct : ℚ} {P : Plan}
    (ok : ∀ k i, Receipt (Event.width k) (P k i))
    (price : paid P 16 ≤ direct)
    (h : ClosedHigh.Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731) :
    Fits (538527079/10^5-151/138*(lo+hi)+(1406857192/10^5-direct)-Draw2754.gain) := by
  obtain ⟨pair,ordinary,deep,both⟩ := ClosedHigh.screenedPrices h
  have b := Ledger2754.mono (totals P ok).2
  rw [lowSplit] at b
  have old := ClosedHigh.screenedFits h low high
  have t := Tail2754.scaled
  rw [coreSplit] at t
  refine ⟨?_,old.2⟩
  unfold paid at price
  unfold Ledger2754.charge Uniform2754.scale at pair ordinary deep both b price
  unfold regularCost heavyCost Ledger2754.charge External.reserve Uniform2754.scale Uniform2754.pad Draw2754.gain
  linarith only [pair,ordinary,deep,both,b,t,price]

theorem pooled {lo hi direct : ℚ} {P : Plan}
    (ok : ∀ k i, Receipt (Event.width k) (P k i))
    (price : paid P 16 ≤ direct)
    (h : ClosedHigh.Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731)
    (pool : 151/138*(lo+hi)+direct ≤ 1945384271/10^5) :
    ∃ room, Fits room ∧ 0 ≤ room + Draw2754.gain := by
  refine ⟨_,replayFits ok price h low high,?_⟩
  linarith only [pool]
#print axioms charges
#print axioms pooled
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
