import SignLogResumeFrame2752

/-! See docs/reduction/SignLogRetryImports2752.md. -/
namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false

structure FailurePrefix (h : Hash) (w : MachineState) (f : Stage) (b : ℕ) : Prop where
  path : ∃ t j, ExitLink image h w t j ∧ j + 45 ≤ b ∧ t.pc = failurePC f ∧
    RetryFrame w t ∧ ∀ q, SavedPath.region q → t.getMem q = w.getMem q

end Alias29.U2752.SignerLog.Scan
