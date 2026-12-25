import Uniform2752ReplayMean
import Uniform2752ScreenedWide
set_option autoImplicit false

/-! UNTESTED, PARTIAL port of `Uniform2754ReplayWide` (`replayFitsWide`, low cap 5000).  Original conjunct 2/3 come from
`screenedFitsWide .2`; conjunct 1 is a `linarith` over 2,754 constants (`Tail2754.scaled`, `gain`, `lowSplit`).
Here conjunct 1 is the hypothesis `close1` (same status as in ReplayMean).  Conjuncts 2/3 are real: they are the
`.2` of `screenedFitsWide` on the 2,752 `FlexSheet`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752.ClosedHigh
open Contacts Batch _root_.Alias29 Short2755.Primary.RootGame.Alias29.Reentry.Policy.Replay2752
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 25000

theorem replayFitsWide2752 (S : Sheet) (hs : 0 ≤ S.scale) (F : FullSheet) (X : FlexSheet S) {Low : Prop}
    {lo hi direct room : ℚ} {use : Fin 28 → Bool}
    (ok : replayOK F use) (leg : Legacy use)
    (price : charge S (tableCost (replayPrice F use false)) ≤ direct)
    (h : Screened S Low lo hi)
    (paired : charge S (smallBill pairedRate) ≤ X.pCap)
    (both : charge S (largeBill (during bothRate)) ≤ X.vCap)
    (low : (X.pCap - X.P0) + (S.scale * lo - X.L0) ≤ X.lowSlack)
    (high : (S.scale * hi - X.D0) + (X.vCap - X.V0) ≤ X.highSlack)
    (close1 : charge S (tableCost (quoteOwners (replayPlan use))) ≤ direct →
      regularCost S + heavyCost S + room ≤ S.budget) :
    Fits S room := by
  have old := screenedFitsWide S hs X h paired both low high
  have fresh := (mono S hs (replayTablesL F use ok leg).2).trans price
  exact ⟨close1 fresh, old.2⟩

#print axioms replayFitsWide2752
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752.ClosedHigh
