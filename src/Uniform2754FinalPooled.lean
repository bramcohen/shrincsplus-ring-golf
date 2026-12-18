import Uniform2754FinalAll
import Uniform2754FinalDetailed
import Uniform2754PairedLowComplete
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Reentry Reentry.Ledger2754 Reentry.Ledger2754.ClosedHigh Contacts Batch
noncomputable section
set_option maxHeartbeats 3000000

theorem pooledDetailed {use : Fin 28 → Bool} {x y deep direct : ℚ}
    (ok : Policy.replayOK use)
    (price : Ledger2754.charge (tableCost (Policy.replayPrice use false)) ≤ direct)
    (guide : Ordinary2754.Guide) {S : Type} (ledger : Ordinary2754.Triple.Ledgers S)
    (a : Ordinary2754.Amounts) (checks : Ordinary2754.DetailedChecks guide a)
    (retained : tableCost (Ordinary2754.precisePrice a) ≤ x/10^6)
    (others : Ordinary2754.Triple.ledgerSum ledger ≤ y/10^6)
    (high : largeBill (during deepRate) ≤ deep/10^6)
    (oc : x+y+123/1000 ≤ 4980) (dc : deep ≤ 2731)
    (pool : 151/138*(x+y+123/1000+deep)+direct ≤ 1945384271/10^5) :
    ∃ room, Fits room ∧ 0 ≤ room+Draw2754.gain := by
  have h : ClosedHigh.Screened (x+y+123/1000) deep :=
    ⟨Uniform2754.PairedLow.verified,
      Ordinary2754.Triple.ledger26 guide ledger (checks.charge.trans retained) others,high⟩
  refine ⟨_,replayFits ok price h oc dc,?_⟩
  linarith only [pool]
#print axioms pooledDetailed
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
