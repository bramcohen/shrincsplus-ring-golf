import SignLogRetainedBankRetry2752
import SignLogRetainedStop2752
import SignLogA5Stopped2752

/-! See SignLogRetainedBankFrom2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (root scanFull)
open Signer.TopTokens (mark)
open SignerLog (sub image)
open SignerLog.Scan (ExitLink Succeeds stopped_link logInv_nil)
open SignerLog.Scan.TargetStages (startup Started visit tailLoaded owner_startup)
open SignerLog.Scan.TargetStages.Retry.A5 (ScanKept selectedKept)
open Uniform2752.GiveUp.Phys (jobPhys)
open Uniform2752.GiveUp.Phys.LogCapPrefix (capDriver gaveUpCap gaveUpCap_iff_stopped)
open SignLogCapPotential (stopped)
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000

variable {sk : SecretKey} {m : Message} {h : Hash} {tree : MachineState} {p : Node × Node}

theorem BootProof.Returned.initialKept (ret : BootProof.Returned sk m h p tree)
    (pair : evalWithAnswerFn h (root scanFull sk) = some p) :
    ∃ s, ExitLink image h (tailEntry sk m) s 4416150000 ∧
      ScanKept (tailEntry sk m) tree h (mark p) [] 0 0 s ∧
      PaidProgressKept (tailEntry sk m) tree h (mark p) (visit sk m) := by
  refine ret.initialKeptOfPaid pair (fun front start => ?_)
  exact paidOfSelectedKept (selectedKept sk m h p tree pair ret front start) start

#print axioms BootProof.Returned.initialKept
end Alias29.U2752.LogCap
