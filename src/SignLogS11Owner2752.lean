import SignLogS11Installed2752
import SignLogComplete2752
import SignLogA5Tail2752
import Top2752LostBound
import SignLogUpperAssembly2752
namespace Alias29.U2752
section
open ShrincsGolf ShrincsGolf.Riscv
open SignerLog (sub)
open SignerLog.Scan.TargetStages (visit S)
open Uniform2752.GiveUp.Phys.LogCapTail (HasCappedRows cap_tail_le)
open LogCap.BootProof (installedStages installedActualCover)
open LostBound (D_lost covers_lost draws_lost onMiss_lost)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem completeOfCappedRows
    (issue : SignerLog.CapIssue.Statement)
    (rows : ∀ sk m μ, HasCappedRows sub visit S sk m μ) :
    images2752.Completeness :=
  images2752_complete_log (b := KeygenTie.budgetOf (KeygenTie.tie 0))
    (KeygenTie.tie_fits 0)
    (fun sk => KeygenTie.path_of_tie_at (KeygenTie.tie sk) rfl (KeygenTie.tie_hm sk))
    (fuel := 2^25) (slots := 15)
    Signer.IssueWire.wire Issued.SplitSalt.ask Signer.IssueWire.accepts
    issue Signer.IssueWire.verify
    (D_lost KeygenTie.plan) (covers_lost KeygenTie.plan) (draws_lost KeygenTie.plan)
    (fun sk => onMiss_lost KeygenTie.plan KeygenTie.narrow sk (KeygenTie.model sk))
    (cap_tail_le installedStages rows installedActualCover)

theorem installedCompleteOfCappedRows
    (rows : ∀ sk m μ, HasCappedRows sub visit S sk m μ) :
    images2752.Completeness :=
  completeOfCappedRows SignerLog.CapIssue.installedStatement rows
end
section
open ShrincsGolf ShrincsGolf.Riscv
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

theorem installedCompleteOfOwnerRows
    (owner : ∀ sk m, InstalledRows.OwnerRows sk m) :
    images2752.Completeness :=
  installedCompleteOfCappedRows (InstalledRows.rows_of_returned
    (fun sk m g p pair => (LogCap.BootProof.topAgreement sk m g p pair).returned) owner)
end
end Alias29.U2752
