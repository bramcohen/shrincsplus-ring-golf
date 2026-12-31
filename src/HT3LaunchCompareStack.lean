import HT3LaunchGroupCompare2752

/-! Statement and proofs; built by the lead before landing.

A sibling comparison leaves the stack pointer where it began. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared.stack {m : Mode} {v z : MachineState} {j : Nat} {l r : Word}
    (b : Compared m v z j l r) : z.getReg .x2 = v.getReg .x2 :=
  b.regs .x2 (by decide)

#print axioms Compared.stack
end Alias29.U2752.HT3.Launch.Group
