import SignLogRetryDispatch2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Attached (Layer stage)
open Uniform2752.Digest (Place)
open Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {h : Hash} {s t w : MachineState} {l : Layer} {p : Place} {i b : ℕ}

theorem report_miss (path : Prefix image h (stop l) w t i)
    (before : LowerFrame w s) (rep : Attached.Route.Report retryExtra p l s t)
    (zero : t.getReg .x10 = 0) (cost : i+4 ≤ b) :
    ∃ u, Prefix image h (stop l) w u (i+4) ∧ Miss w u (stage l) (i+4) b := by
  have pc : t.pc = (lowerRow l).caller := rep.back.trans (by cases l <;> rfl)
  have fr := before.trans (LowerFrame.of_full rep.frame)
  have eq : (lowerRow l).test = stop l := by cases l <;> rfl
  rw [← eq] at path ⊢
  rw [show stage l = failedStage (lowerRow l) by cases l <;> rfl]
  exact dispatch_zero (r := lowerRow l) path fr rep.base pc zero cost

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
