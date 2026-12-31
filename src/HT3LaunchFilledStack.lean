import HT3LaunchLazyTip2752
import HT3LaunchAppendedStack

/-! Statement and proofs; built by the lead before landing.

A filled tip leaves the stack pointer where the fill began. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Filled.stack {m : Mode} {h : Hash} {s u v z : MachineState} {c : Nat → Nat} {j : Nat}
    (b : Filled m h s u v z c j) : z.getReg .x2 = u.getReg .x2 :=
  Appended.stack b.append

#print axioms Filled.stack
end Alias29.U2752.HT3.Launch.Group.Lazy
