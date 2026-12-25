import Uniform2752LedgerCore
import Uniform2752FinalPFixedRow
import Uniform2754FinalPStrong
import Uniform2754FinalPostedGame
set_option autoImplicit false
/-! Parametric twin of `postedMasked` from `Uniform2754FinalPostedGame`: a strong failure pattern
at a scan input `v : Input P` gives a `Spec P`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2752P
open Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2752 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754
def postedMasked (P : _root_.Alias29.U2754.DigestP.Point) (v : Wide.Scan2754P.Input P)
    (f : Failures) (h : strong f) : Spec P :=
  ⟨v,⟨f.leaf,f.branch,f.suffix,f.top,h.1,h.2.1,h.2.2.1,Nat.eq_zero_of_le_zero h.2.2.2,
    Fintype.card_fin _⟩⟩
end
end Short2755.Primary.RootGame.Alias29.External.Strong2752P