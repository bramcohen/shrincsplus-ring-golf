import HT3LaunchLazyResult2752

/-! Statement and proofs; built by the lead before landing.

A returned lazy pair append leaves the stack pointer where the search began. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s u t v z : MachineState} {a : Draw}
  {w : List Word} {n p i : Nat}

theorem Returned.stack (b : Returned m h s u t v z a w n p i) :
    z.getReg .x2 = u.getReg .x2 :=
  (b.append.inserted.regs .x2 (by decide)).trans (b.choice.toSaved.regs .x2 (by decide))

#print axioms Returned.stack
end Alias29.U2752.HT3.Launch.Group.Lazy
