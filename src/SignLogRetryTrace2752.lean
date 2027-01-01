import SignLogRetryLower2752

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Uniform2754.Calls.Digest (Stage)
open Alias29.U2752.Signer.Scan
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

structure LowerTrace (h : Hash) (s t : MachineState) (j : ℕ) : Prop where
  link : ExitLink image h s t j
  frame : LowerFrame s t

variable {h : Hash} {s t u : MachineState} {j k c b : ℕ} {f : Stage}

theorem LowerFrame.failure (a : LowerFrame s t) (stack : t.getReg .x2 = 0x18d0)
    (pc : t.pc = failurePC f) (link : ExitLink image h s t j) (room : j + 45 ≤ b) :
    FailurePrefix h s f b :=
  ⟨t,j,link,room,pc,a.retry stack,fun q w => a.route q (.inr (.inr (.inl (.inl w))))⟩

theorem LowerTrace.refl : LowerTrace h s s 0 :=
  ⟨ExitLink.refl,⟨fun _ _ => rfl,fun _ _ => rfl⟩⟩

theorem LowerTrace.trans (a : LowerTrace h s t j) (d : LowerTrace h t u k) :
    LowerTrace h s u (j+k) := ⟨a.link.trans d.link,a.frame.trans d.frame⟩

theorem LowerTrace.handoff {l : Attached.Layer} {r i : ℕ} {pairs : Lower.Pairs}
    (run : Steps image t j c u) (out : Attached.Handoff l r i pairs t u)
    (pads : PathWire.SamePads t u) :
    LowerTrace h t u j := ⟨ExitLink.steps run,LowerFrame.handoff out pads⟩

#print axioms LowerTrace.handoff

inductive RetryCut (t : MachineState) : Stage → ℕ → Prop where
  | handler (f : Stage) (pc : t.pc = failurePC f) : RetryCut t f 45
  | zero (r : Refusal.Row) (pc : t.pc = r.caller) (status : t.getReg .x10 = 0) :
      RetryCut t (failedStage r) 49
  | refused (r : Refusal.Row) (pc : t.pc = r.stop) (status : t.getReg .x10 = 4)
      (base : t.getReg .x3 = r.control) (link : t.getMem r.control = r.caller) :
      RetryCut t (failedStage r) 54

theorem LowerTrace.failure (path : LowerTrace h s t j)
    (stack : t.getReg .x2 = 0x18d0) (cut : RetryCut t f k) (room : j + k ≤ b) :
    FailurePrefix h s f b := by
  cases cut with
  | handler _ pc => exact path.frame.failure stack pc path.link room
  | zero r pc status => exact path.frame.zero r path.link room pc status stack
  | refused r pc status base link =>
    exact path.frame.refusal r path.link room pc status base link stack

end Alias29.U2752.SignerLog.Scan
