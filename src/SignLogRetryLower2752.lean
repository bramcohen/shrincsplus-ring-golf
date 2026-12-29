import SignLogLowerFrame2752
import SignLogRetryZero2752

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000

variable {s t : MachineState} {h : Hash} {j b : ℕ}

theorem LowerFrame.extra (fr : LowerFrame s t) : Attached.Route.Frame retryExtra s t := by
  intro q hq
  rcases hq with h | h | (h | ⟨i,hi,rfl⟩) | h
  · exact fr.route _ (.inl h)
  · exact fr.route _ (.inr (.inl h))
  · exact fr.route _ (.inr (.inr (.inl h)))
  · exact fr.log i hi
  · exact fr.route _ (.inr (.inr (.inr h)))

theorem LowerFrame.zero (fr : LowerFrame s t) (r : Refusal.Row)
    (link : ExitLink image h s t j) (room : j + 49 ≤ b)
    (pc : t.pc = r.caller) (zero : t.getReg .x10 = 0) (stack : t.getReg .x2 = 0x18d0) :
    FailurePrefix h s (failedStage r) b :=
  zero_prefix r link room pc zero stack fr.extra

theorem LowerFrame.refusal (fr : LowerFrame s t) (r : Refusal.Row)
    (path : ExitLink image h s t j) (room : j + 54 ≤ b)
    (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (stack : t.getReg .x2 = 0x18d0) : FailurePrefix h s (failedStage r) b :=
  refusal_prefix r path room pc four base link (fr.retry stack)
    (fun q hq => fr.route q (.inr (.inr (.inl (.inl hq)))))

def lowerRow : Attached.Layer → Refusal.Row
  | .ht2 => .ht2
  | .ht1 => .ht1
  | .ht0 => .ht0

theorem report_zero {p : Place} {l : Attached.Layer}
    (rep : Attached.Route.Report SavedPath.region p l s t)
    (log : Refusal.LogFrame s t) (path : ExitLink image h s t j)
    (room : j + 49 ≤ b) (zero : t.getReg .x10 = 0) :
    FailurePrefix h s (Attached.stage l) b := by
  have fr : LowerFrame s t := ⟨rep.frame,log⟩
  rw [show Attached.stage l = failedStage (lowerRow l) by cases l <;> rfl]
  exact fr.zero (lowerRow l) path room (rep.back.trans (by cases l <;> rfl)) zero rep.base

end Alias29.U2752.SignerLog.Scan
