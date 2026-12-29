import SignLogCapRefusalPrefix2752
import SignLogRetryHandoff2752

namespace Alias29.U2752.SignerLog.Refusal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

private theorem zero_at (r : Row) :
    CodeAt image r.caller [0x00400313,0x00651463] ∧
      CodeAt image (r.caller + 12) [0x00051463] := by
  cases r <;> constructor <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl

private theorem zero_jump (r : Row) (s : MachineState) (pc : s.pc = r.caller + 16) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = r.failure ∧ (∀ i, t.getReg i = s.getReg i) ∧
      t.mem = s.mem ∧ (∀ x, t.getMem x = s.getMem x) := by
  cases r with
  | ht0 => exact Log.to_branch s pc
  | ht1 | ht2 =>
    exact Log.site (CodeAt.of_take (by decide) (by decide) (by decide) rfl) (by decide) rfl
      ⟨rfl,rfl⟩ (fun i => by cases i <;> rfl) rfl rfl s pc
  | owner4 => exact Log.to_owner₁ s pc
  | owner5 => exact Log.to_owner₂ s pc
  | owner6 => exact Log.to_owner₃ s pc


theorem Row.zero_return (r : Row) (s : MachineState) (pc : s.pc = r.caller)
    (zero : s.getReg .x10 = 0) :
    ∃ t, Steps image s 4 4 t ∧ t.pc = r.failure ∧ t.getReg .x2 = s.getReg .x2 ∧
      ∀ q, t.getMem q = s.getMem q := by
  let u := (s.setReg .x6 4).setPC (r.caller + 4)
  let v := u.setPC (r.caller + 12)
  let y := v.setPC (r.caller + 16)
  obtain ⟨first,last⟩ := zero_at r
  have li : fetch image s = some (.base (.ADDI .x6 .x0 4)) :=
    (CodeAt.fetch first _ pc).trans rfl
  have four : ordinaryStep s (.base (.ADDI .x6 .x0 4)) = some u := by
    change some ((s.setReg .x6 4).setPC (s.pc + 4)) = _
    rw [pc]
  have check4 : fetch image u = some (.base (.BNE .x10 .x6 8)) :=
    (CodeAt.fetch_at first 1 _ rfl u rfl).trans rfl
  have skip : ordinaryStep u (.base (.BNE .x10 .x6 8)) = some v := by
    have z : u.getReg .x10 = 0 := zero
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,z]
    change some (u.setPC (r.caller + 4 + 8)) = _
    rw [BitVec.add_assoc]
    rfl
  have check0 : fetch image v = some (.base (.BNE .x10 .x0 8)) :=
    (CodeAt.fetch last v rfl).trans rfl
  have take : ordinaryStep v (.base (.BNE .x10 .x0 8)) = some y := by
    have z : v.getReg .x10 = 0 := zero
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true,z]
    change some (v.setPC (r.caller + 12 + 4)) = _
    rw [BitVec.add_assoc]
    rfl

  obtain ⟨t,step,done,regs,_,mem⟩ := zero_jump r y rfl
  exact ⟨t,.step li four (.step check4 skip (.step check0 take step)),done,regs .x2,mem⟩

end Alias29.U2752.SignerLog.Refusal

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem zero_prefix {h : Hash} {w s : MachineState} {j b : ℕ}
    (r : Refusal.Row) (path : ExitLink image h w s j) (room : j + 49 ≤ b)
    (pc : s.pc = r.caller) (zero : s.getReg .x10 = 0)
    (stack : s.getReg .x2 = 0x18d0) (frame : Attached.Route.Frame retryExtra w s) :
    FailurePrefix h w (failedStage r) b := by
  obtain ⟨fr,keep⟩ := route_retry stack frame
  obtain ⟨v,run,done,sp,mem⟩ := r.zero_return s pc zero
  have eq : r.failure = failurePC (failedStage r) := by cases r <;> rfl
  exact ⟨v,_,path.trans (ExitLink.steps run),by omega,done.trans eq,
    ⟨sp.trans stack,fun q hq => (mem q).trans (fr.mem q hq)⟩,
    fun q hq => (mem q).trans (keep q hq)⟩

end Alias29.U2752.SignerLog.Scan
