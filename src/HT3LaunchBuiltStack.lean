import HT3LaunchGroupTip2752

/-! Statement and proofs; built by the lead before landing.

A completed node leaves the stack pointer where the seek found it. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Built.stack_from_seek {m : Mode} {s u v : MachineState} {w ws : List Word}
    {i j : Nat} {d : Word} (a : Seeking m s u w i) (b : Built m s u v w ws j d) :
    v.getReg .x2 = u.getReg .x2 :=
  (b.live.regs .x2 (by decide)).trans (a.live.regs .x2 (by decide)).symm

#print axioms Built.stack_from_seek
end Alias29.U2752.HT3.Launch.Group
