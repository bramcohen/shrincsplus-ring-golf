import HT3LaunchLeftCompare2752

/-! Statement and proofs; built by the lead before landing.

A left-hand comparison leaves the stack pointer where it began. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LeftCompared.stack {m : Mode} {u v : MachineState} {j : Nat} {d r : Word}
    (c : LeftCompared m u v j d r) : v.getReg .x2 = u.getReg .x2 :=
  c.regs .x2 (by decide)

#print axioms LeftCompared.stack
end Alias29.U2752.HT3.Launch.Group
