import HT3RootScan2752

/-! Statement and proofs; built by the lead before landing.

A returned top call keeps the startup and count workspace and the stack register of its entry state. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem Workspace.returned {entry s t : MachineState} {ra status : Word}
    {p : _}
    (out : Alias29.U2752.TopCall.Returned s t ra status p) (w : Workspace entry s) :
    Workspace entry t := by
  refine ⟨(out.regs .x2 (by decide)).trans w.state, fun a ha => ?_⟩
  have g : t.getMem a = s.getMem a := by simp only [MachineState.getMem, out.mem]
  rw [g]
  exact w.frame a ha

#print axioms Workspace.returned
end Alias29.U2752.HT3.Root
