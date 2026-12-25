import Uniform2752ReplayCore
import Uniform2752ScreenedCore
import Uniform2754Tail
import Alias29Balance
set_option autoImplicit false

/-! UNTESTED, PARTIAL port of `Uniform2754ReplayMean` (`replayFitsMean`).
Done: the numeral-free reduction (replayed tables <= charged price bounds), `replayCharges`.
NOT done (honest): the three `linarith` closures of `Fits` use 2,754 constants hidden behind `Tail2754.scaled`,
`Draw2754.gain`, `lowSplit/coreSplit`, `mono (tableDirect ..)` and the room base numerals 538527079/10^5, 1406857192/10^5,
5000, 2731.  Those cannot be stated without the 2,752 sheet, so `replayFitsMean2752` takes them as the hypothesis
`close` (a function of the charged facts to `Fits`) to be filled by the 2,752 linarith run.  It is a template, not a proof of fit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752.ClosedHigh
open Contacts Batch _root_.Alias29 Short2755.Primary.RootGame.Alias29.Reentry.Policy.Replay2752
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

theorem replayCharges (S : Sheet) (hs : 0 ≤ S.scale) (F : FullSheet) {direct M : ℚ} {use : Fin 28 → Bool}
    (ok : replayOK F use) (leg : Legacy use)
    (price : charge S (tableCost (replayPrice F use false)) ≤ direct)
    (mean : charge S (tableCost (replayPrice F use true)) ≤ M) :
    charge S (tableCost (quoteOwners (replayPlan use))) ≤ direct ∧
    charge S (tableCost (quoteFirst (replayPlan use))) ≤ M :=
  ⟨(mono S hs (replayTablesL F use ok leg).2).trans price,
   (mono S hs (replayTablesL F use ok leg).1).trans mean⟩

theorem replayFitsMean2752 (S : Sheet) (hs : 0 ≤ S.scale) (F : FullSheet) {direct M room : ℚ}
    {use : Fin 28 → Bool} (ok : replayOK F use) (leg : Legacy use)
    (price : charge S (tableCost (replayPrice F use false)) ≤ direct)
    (mean : charge S (tableCost (replayPrice F use true)) ≤ M)
    (close : charge S (tableCost (quoteOwners (replayPlan use))) ≤ direct →
      charge S (tableCost (quoteFirst (replayPlan use))) ≤ M → Fits S room) :
    Fits S room :=
  close (replayCharges S hs F ok leg price mean).1 (replayCharges S hs F ok leg price mean).2

#print axioms replayCharges
#print axioms replayFitsMean2752
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752.ClosedHigh
