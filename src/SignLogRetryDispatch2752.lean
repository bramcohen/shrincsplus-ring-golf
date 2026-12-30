import SignLogStoppedRefusal2752
import SignLogRetryPrefix2752

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {h : Hash} {s t : MachineState} {r : Refusal.Row} {i j b : ℕ}

theorem dispatch (path : Prefix image h r.test s t i) (fr : LowerFrame s t)
    (stack : t.getReg .x2 = 0x18d0)
    (suffix : ∃ u, Prefix image h r.test t u j ∧ u.pc = r.failure ∧
      u.getReg .x2 = t.getReg .x2 ∧ ∀ q, u.getMem q = t.getMem q)
    (cost : i+j ≤ b) :
    ∃ u, Prefix image h r.test s u (i+j) ∧ Miss s u (failedStage r) (i+j) b := by
  obtain ⟨u,run,done,base,mem⟩ := suffix
  refine ⟨u,path.trans run,done.trans (by cases r <;> rfl),base.trans stack,?_,cost⟩
  exact ⟨fun q hq => (mem q).trans (fr.route q hq),
    fun x hx => (mem _).trans (fr.log x hx)⟩

theorem dispatch_zero (path : Prefix image h r.test s t i) (fr : LowerFrame s t)
    (stack : t.getReg .x2 = 0x18d0) (pc : t.pc = r.caller) (zero : t.getReg .x10 = 0)
    (cost : i+4 ≤ b) :
    ∃ u, Prefix image h r.test s u (i+4) ∧ Miss s u (failedStage r) (i+4) b :=
  dispatch path fr stack (r.stopped_zero h t pc zero) cost

theorem dispatch_four (path : Prefix image h r.test s t i) (fr : LowerFrame s t)
    (stack : t.getReg .x2 = 0x18d0) (pc : t.pc = r.stop) (four : t.getReg .x10 = 4)
    (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller)
    (cost : i+9 ≤ b) :
    ∃ u, Prefix image h r.test s u (i+9) ∧ Miss s u (failedStage r) (i+9) b :=
  dispatch path fr stack (r.stopped_refusal h pc four base link) cost

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry
