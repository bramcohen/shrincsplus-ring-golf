import HT3LaunchLazyVisit2752
import HT3LaunchPickedStack
import HT3LaunchTransitionStack

/-! Statement and proofs; built by the lead before landing.

A lazy visit leaves the stack pointer where the ask began. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Visit.stack {m : Mode} {h : Hash} {s u t z : MachineState} {c : Nat → Nat} {a : Draw}
    {x y b : Nat} (v : Visit m h s u t z c a x y b) : z.getReg .x2 = u.getReg .x2 :=
  (Transition.stack v.search).trans v.picked.stack

#print axioms Visit.stack
end Alias29.U2752.HT3.Launch.Group.Lazy
