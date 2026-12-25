import Uniform2752ChainPhysicalInvoiceWarm
import Uniform2752ReplayWide
import Uniform2752ReplayCore
set_option autoImplicit false

/- 2,752 version of Uniform2754ChainPhysicalInvoiceWarmTen (supersedes the draft in reuse2752misc).
The 2,754 file proves `warmTenFit` with total <= 4984731/1000, deep 1012982/1000 and the 2,754 ledger via `replayFitsWide`
(caps 5000, 2731, room 538527079/10^5, 151/138, 1406857192/10^5).  Here the ledger is a `Ledger2752.Sheet S`, the replay
data a `FullSheet`/`FlexSheet`, and the numbers `lo`, `hi`, `direct` and the final room fact are hypotheses; the result is
`Fits S room`, via `replayFitsWide2752` (itself partial: its `close1` is a hypothesis).  `Low` stands for the raised-checks
conjunct (2,754: `PairedLow.verified`) which is supplied with `physicalLow`.  Depends on drafts reuse2752replay (ReplayWide,
ReplayCore) and reuse2752misc (ChainPhysicalInvoiceWarm: `Prices`, `Inputs`, `physicalLow`). Not compiled. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752 Short2755.Primary.RootGame.Alias29.Reentry.Ledger2752.ClosedHigh
open Short2755.Primary.RootGame.Alias29.Reentry.Policy.Replay2752
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem warmTenFitAt2752 (S : Sheet) (hs : 0 ≤ S.scale) (F : FullSheet) (X : FlexSheet S) {Low : Prop}
    {p : Prices exactRows} {lo hi direct room : ℚ} {use : Fin 28 → Bool}
    (h : Inputs p) (verified : Low)
    (deep : largeBill (during deepRate) ≤ hi / 10^6)
    (ok : replayOK F use) (leg : Legacy use)
    (price : charge S (tableCost (replayPrice F use false)) ≤ direct)
    (total : p.total ≤ lo)
    (paired : charge S (smallBill pairedRate) ≤ X.pCap)
    (both : charge S (largeBill (during bothRate)) ≤ X.vCap)
    (lowSlack : (X.pCap - X.P0) + (S.scale * lo - X.L0) ≤ X.lowSlack)
    (highSlack : (S.scale * hi - X.D0) + (X.vCap - X.V0) ≤ X.highSlack)
    (close1 : charge S (tableCost (quoteOwners (replayPlan use))) ≤ direct →
      regularCost S + heavyCost S + room ≤ S.budget) :
    Fits S room := by
  have ord : smallBill deepRate ≤ p.total / 10^6 :=
    physicalLow p h.three h.complete h.incomplete h.late h.retained
  have ready : Screened S Low lo hi :=
    ⟨verified, ord.trans (div_le_div_of_nonneg_right total (by norm_num)), deep⟩
  exact replayFitsWide2752 S hs F X ok leg price ready paired both lowSlack highSlack close1

#print axioms warmTenFitAt2752
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
