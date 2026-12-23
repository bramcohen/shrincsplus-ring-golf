import Uniform2754FinalReserve
import Uniform2754ChainPhysicalInvoiceBatched
import Alias29ColumnScreen

/-! The whole contest statement from its open items. Every hypothesis of `certificate_of_leaves` is
something not yet proved for `candidate`; when all of them are discharged the certificate follows with
no further argument. `docs/SKELETON.md` lists what each hypothesis breaks into and what evidence
exists for it. `candidate` is the 2755 byte candidate of `Alias29Images`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Short2755.Primary.RootGame.Alias29.External
open Contacts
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

/-- The security field from the six price inequalities and one reduction per player and query
count. -/
theorem security_of_leaves
    (prices : Inputs batchedTargets)
    (deep : largeBill (during deepRate) ≤ batchedDeep / 10^6)
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 →
      Nonempty (Screen (machinePrograms candidate) player Q)) :
    candidate.Security := by
  obtain ⟨room, fits, ok⟩ := batchedFit prices deep
  exact (Reentry.Ledger2754.unscaled fits ok).screened red

/-- The certificate from every open item. `admission` is already proved. -/
theorem certificate_of_leaves {C : ℕ}
    (completeness : candidate.Completeness)
    (compressionBudgets : candidate.CompressionBudgets)
    (verificationCycles : candidate.VerificationCycles C)
    (verificationCycleLimit : C ≤ candidate.sizes.signature * VERIFICATION_CYCLES_PER_BYTE)
    (verificationCompressionLimit : candidate.VerificationCompressionLimit)
    (termination : candidate.Termination)
    (prices : Inputs batchedTargets)
    (deep : largeBill (during deepRate) ≤ batchedDeep / 10^6)
    (red : ∀ player Q, 3 ≤ Q → Q ≤ 2^127 →
      Nonempty (Screen (machinePrograms candidate) player Q)) :
    Certificate candidate C :=
  { admission := admission
    completeness := completeness
    compressionBudgets := compressionBudgets
    verificationCycles := verificationCycles
    verificationCycleLimit := verificationCycleLimit
    verificationCompressionLimit := verificationCompressionLimit
    security := security_of_leaves prices deep red
    termination := termination }

#print axioms security_of_leaves
#print axioms certificate_of_leaves
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
