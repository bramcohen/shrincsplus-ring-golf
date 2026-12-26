import Uniform2754FinalPStrong
import Uniform2754FinalPostedGame
/-!
Statement and proofs; built by the lead before landing.

Adapted from oldwork Uniform2754FinalPPostedGame.lean; changes: the import of the old
`Uniform2754FinalPFixedRow` is dropped (the proof does not use it; `Failures`, `strong` come from
`Uniform2754FinalPostedGame` via its imports, `Spec P` from `Uniform2754FinalPStrong`); the definition
and its proof are verbatim.

Restates `postedMasked` (`Uniform2754FinalPostedGame.lean:42`): a failure pattern `f : Failures` with
`strong f` (leaf <= 614407, branch <= 82, suffix <= 2, top = 0) at a scan input `v : Wide.Scan2754P.Input P`
gives a `Spec P`, for any `P : Alias29.U2754.DigestP.Point`. Functions of P: `Input P`, `Spec P`. Literals
that stay: the strong-pattern bounds and `Fin 512`/`Fin 412` data (not functions of K).

Named hypotheses: none (it is a definition; only `h : strong f`, a structural argument; its 5713 status
is (a) trivial, no scan-range or ledger hypothesis occurs; the strong-pattern bounds are inputs).
Joint satisfiability: there are no hypotheses beyond `strong f`, satisfied by `f` with empty finsets. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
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
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754
def postedMasked (P : _root_.Alias29.U2754.DigestP.Point) (v : Wide.Scan2754P.Input P)
    (f : Failures) (h : strong f) : Spec P :=
  ⟨v,⟨f.leaf,f.branch,f.suffix,f.top,h.1,h.2.1,h.2.2.1,Nat.eq_zero_of_le_zero h.2.2.2,
    Fintype.card_fin _⟩⟩
#print axioms postedMasked
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
