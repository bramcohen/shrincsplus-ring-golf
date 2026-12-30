import SignLogIndexedBootProof2752
import SignLogIndexedBoot2752
import SignLogOwnerFront2752

/-! See docs/reduction/SignLogIndexedBootProof2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open SignerLog.Scan.TargetStages (OwnerStartup owner_startup visit Started startup)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {sk : SecretKey} {m : Message}

theorem paths
    (top : ∀ (h : Hash) (p : Node × Node), evalWithAnswerFn h (root scanFull sk) = some p →
      ∃ tree, Returned sk m h p tree)
    (paid : ∀ (h : Hash) (p : Node × Node) (tree : MachineState),
      evalWithAnswerFn h (root scanFull sk) = some p → Returned sk m h p tree →
      OwnerStartup sk m h → Started sk m h (evalWithAnswerFn h (startup sk m)) →
      PaidProgress (tailEntry sk m) tree h (mark p) (visit sk m)) :
    BootPaths sk m := by
  intro h p pair
  obtain ⟨tree,back⟩ := top h p pair
  obtain ⟨frame,limit,safe,span⟩ := back.boot
  exact ⟨tree,back.pair,frame,limit,safe,span,paid h p tree pair back (owner_startup frame limit span)⟩

#print axioms paths
end Alias29.U2752.LogCap.BootProof
