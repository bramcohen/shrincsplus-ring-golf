import Uniform2754LedgerConnect
import Alias29ColumnSecurity

/-! UNTESTED. The contest statement from the fitted budget. `Ledger.security` (in `Alias29ColumnSecurity`) needs a ledger as a
hypothesis; `ledger_of_fits` (in `Uniform2754LedgerConnect`) builds one from `Fits room` with `0 <= room + gain`, the output of
the chain theorems (`ChainDetailed.S9.pooled` and `ChainBins.pooledMemo`). The remaining hypotheses are those of
`Ledger.security`: the ideal programs and their output and call comparisons, the keygen call count, and the reductions.
`candidate` is the fixed candidate of `Alias29Images` (signature size 2755), so this is not a statement about a 2754 instance. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
open _root_.Alias29.Digest Batch
open CellChoice.Build CellChoice.Build.KeyTail
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.Contest _root_.Alias29.Images ShrincsGolf

theorem security_of_fits {room : ℚ} (h : Reentry.Ledger2754.Fits room)
    (ok : 0 ≤ room + Draw2754.gain) (ideal : Algorithms)
    (out : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      (evalWithAnswerFn h (candidate.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      calls h (ideal p input) ≤ calls h (candidate.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Reduction ideal player Q)) :
    candidate.Security :=
  Ledger.security (Reentry.Ledger2754.ledger_of_fits h ok) ideal out fund kg red

theorem security_of_chain (h : ∃ room, Reentry.Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain)
    (ideal : Algorithms)
    (out : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      (evalWithAnswerFn h (candidate.run p input)).output = evalWithAnswerFn h (ideal p input))
    (fund : ∀ (h : Hash) (p : Program) (input : Input candidate.sizes p),
      calls h (ideal p input) ≤ calls h (candidate.run p input))
    (kg : ∀ h sk, 3 ≤ calls h (ideal .keygen sk))
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 → Nonempty (Reduction ideal player Q)) :
    candidate.Security := by
  obtain ⟨room, f, ok⟩ := h
  exact security_of_fits f ok ideal out fund kg red

#print axioms security_of_fits
#print axioms security_of_chain
end
end Short2755.Primary.RootGame.Alias29.External
