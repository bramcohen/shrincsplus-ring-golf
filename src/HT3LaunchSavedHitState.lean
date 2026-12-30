import HT3LaunchLazySaved2752
import HT3LaunchRoundState

/-! Statement and proofs; built by the lead before landing.

A saved-hit round services its row and carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Round.saved_hit_state {m : Mode} {h : Hash} {entry s u z : MachineState}
    {c : Nat → Nat} {a : Draw} {n : Nat} (b : Round m h s u z c a 25 n 1)
    (p : Demand u c a) (lo : 206 ≤ a.j) (room : c a.j < Frames.capacity a.j)
    (balanced : Balanced c a) (used : 0 < a.seen) (inv : Inventory s u c)
    (state : CallerState entry u) :
    Service m h s u z c (bump c a.j 1) a.j n 0 1 ∧ CallerState entry z :=
  ⟨b.saved_hit p lo room balanced used inv, b.callerState p inv room state⟩

#print axioms Round.saved_hit_state
end Alias29.U2752.HT3.Launch.Group.Lazy
