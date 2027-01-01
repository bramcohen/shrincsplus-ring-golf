import HT3LaunchLazyPersistent2752
import HT3LaunchCallerDescend

/-! Statement and proofs; built by the lead before landing.

A full child branch out of a lazy ask is blocked and carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Asking.full_state {m : Mode} {h : Hash} {entry s u : MachineState} {seed : BitVec 128}
    {ra sp : Word} {c : Nat → Nat} {a : Draw} (p : Asking m u c a) (lo : 206 ≤ a.j)
    (inv : Inventory s u c) (r : Loaded m h seed ra sp s) (full : c a.child = 5)
    (state : CallerState entry u) :
    ∃ z, Steps m.image u 22 22 z ∧ Kept u z ∧ z.pc = loc (seek m) 159 ∧
      z.getReg .x4 = addr a.child ∧ Blocked m z c a.j ∧ CallerState entry z := by
  rcases p.pick lo inv r with ⟨_, z, run, keep, pc, frame⟩ | ⟨t, steps, pk⟩
  · exact ⟨z, run, keep, pc, frame, p.blocked lo inv full pc frame, state.descend keep⟩
  · have := pk.room
    omega

#print axioms Asking.full_state
end Alias29.U2752.HT3.Launch.Group.Lazy
