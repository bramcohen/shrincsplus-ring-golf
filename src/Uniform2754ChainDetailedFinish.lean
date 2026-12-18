import Uniform2754ChainDetailedMatch
import Uniform2754ChainCompactStore
namespace Uniform2754.ChainDetailed.S9
open Short2755.Primary.RootGame.Alias29
open Reentry Contacts ChainCompact.Page.Dataset
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

theorem prices : Match store v 16 := by
  intro k i r hr
  exact aligned k i r hr

theorem bound : ChainBins.paid (plan store) 16 ≤ ceiling :=
  (sumEq prices).le.trans direct

theorem pooled {lo hi : ℚ} (ok : Checks store)
    (h : Ledger2754.ClosedHigh.Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731)
    (pool : lo+hi ≤ 62378397285/10^7) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain := by
  apply assembled ok prices direct h low high
  unfold ceiling
  linarith only [pool]

theorem slack {lo hi : ℚ} (ok : Checks store)
    (h : Ledger2754.ClosedHigh.Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731) :
    ∃ room, Ledger2754.Fits room ∧
      room + Draw2754.gain = 1945384271/10^5 - ceiling - 151/138*(lo+hi) :=
  ⟨_,ChainBins.replayFits (authorized ok) bound h low high,by ring⟩
#print axioms bound
#print axioms pooled
#print axioms slack
end Uniform2754.ChainDetailed.S9
