import HT3Workspace2752
import HT3RootReturn2752

/-! Statement and proofs; built by the lead before landing.

A root return keeps the caller state of the launch. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem CallerState.root_return {entry s t : MachineState} {ra status : Word}
    {p : _} (out : Alias29.U2752.HT3.Root.Returned s t ra status p)
    (a : CallerState entry s) : CallerState entry t :=
  a.move (out.regs .x2 (by decide))
    (fun q _ => by simp only [MachineState.getMem, out.mem])

#print axioms CallerState.root_return
end Alias29.U2752.HT3.Launch
