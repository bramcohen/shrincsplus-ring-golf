import HT3LaunchWorkStack
import HT3LaunchLazyBalance2752
import HT3LaunchLazyService2752

/-! Statement and proofs; built by the lead before landing.

An aside and a service leave the stack pointer where they began. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Aside.stack {m : Mode} {h : Hash} {s u z : MachineState} {c d : Nat → Nat}
    {j x y : Nat} (w : Aside m h s u z c d j x y) (inv : Inventory s u c) :
    z.getReg .x2 = u.getReg .x2 :=
  w.toWork.stack inv

theorem Service.stack {m : Mode} {h : Hash} {s u z : MachineState} {c d : Nat → Nat}
    {j n draws pairs : Nat} (sv : Service m h s u z c d j n draws pairs)
    (inv : Inventory s u c) (i : Nat) (away : Away j i) :
    z.getReg .x2 = u.getReg .x2 :=
  (sv.work i away).stack inv

#print axioms Aside.stack
#print axioms Service.stack
end Alias29.U2752.HT3.Launch.Group.Lazy
