import HT3LaunchRefillCompare2752
import HT3LaunchRefilledStack

/-! Statement and proofs; built by the lead before landing.

A refilled comparison at frame 256 leaves the stack pointer where the refill began. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.stack {m : Mode} {h : Hash} {s x z y t : MachineState} {k : Nat}
    (p : Prepared m h s x z) (b : Compared256 m h s z y t k) :
    t.getReg .x2 = z.getReg .x2 :=
  (b.result.regs .x2 (by decide)).trans (Refilled.stack p b.source)

#print axioms Compared256.stack
end Alias29.U2752.HT3.Launch.Group
