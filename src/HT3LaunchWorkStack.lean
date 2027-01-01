import HT3LaunchLazyResume2752

/-! Statement and proofs; built by the lead before landing.

An intervening lazy work run leaves the stack pointer where it began. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Work.stack {m : Mode} {h : Hash} {s u z : MachineState} {c e : Nat → Nat}
    {j steps blocks : Nat} (b : Work m h s u z c e j steps blocks) (inv : Inventory s u c) :
    z.getReg .x2 = u.getReg .x2 :=
  (b.inventory.live.regs .x2 (by decide)).trans (inv.live.regs .x2 (by decide)).symm

#print axioms Work.stack
end Alias29.U2752.HT3.Launch.Group.Lazy
