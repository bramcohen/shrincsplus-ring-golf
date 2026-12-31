import HT3LaunchLazyResume2752

/-! Statement and proofs; built by the lead before landing.

A suspended row leaves room in the tip that it was suspended from. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Suspended.room {m : Mode} {s t : MachineState} {c : Nat → Nat} {a : Draw} {i : Nat}
    (b : Suspended m s t (bump c a.j 1) (a.next i)) : c a.j < Frames.capacity a.j := by
  have lt : a.j < 412 := b.hi
  have bound := (b.inv.lists a.j b.lo (by omega)).bound
  rw [bump, if_pos rfl] at bound
  omega

#print axioms Suspended.room
end Alias29.U2752.HT3.Launch.Group.Lazy
