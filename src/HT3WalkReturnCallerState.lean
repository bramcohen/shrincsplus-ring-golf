import HT3Workspace2752
import TopReturn2752

/-! Statement and proofs; built by the lead before landing.

A return from a top call keeps the caller state of the launch. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem CallerState.return_ {entry s t : MachineState} {ra status : Word}
    {p : _} (out : Alias29.U2752.TopCall.Returned s t ra status p)
    (a : CallerState entry s) : CallerState entry t :=
  a.move (out.regs .x2 (by decide))
    (fun q _ => by simp only [MachineState.getMem, out.mem])

#print axioms CallerState.return_
end Alias29.U2752.HT3.Launch
