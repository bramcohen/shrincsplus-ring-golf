import HT3LaunchRoundState
import HT3LaunchTransitionStack

/-! Statement and proofs; built by the lead before landing.

A lazy round leaves the stack pointer where it began. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Round.stack {m : Mode} {h : Hash} {s u z : MachineState} {c : Nat → Nat} {a : Draw}
    {k steps blocks : Nat} (b : Round m h s u z c a k steps blocks) :
    z.getReg .x2 = u.getReg .x2 :=
  Transition.stack b

#print axioms Round.stack
end Alias29.U2752.HT3.Launch.Group.Lazy
