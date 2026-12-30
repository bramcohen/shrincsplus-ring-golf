import HT3LaunchLazyDispatch2752
import HT3LaunchStopState
import HT3LaunchRoundState

/-! Statement and proofs; built by the lead before landing.

A lazy arrival either stops or runs one round, and either way carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Arrival.dispatch_state {m : Mode} {h : Hash} {entry s u : MachineState}
    {seed : BitVec 128} {ra sp : Word} {c : Nat → Nat} {a : Draw} {k : Nat}
    (d : Arrival m u c a k) (inv : Inventory s u c) (r : Loaded m h seed ra sp s)
    (state : CallerState entry u) :
    (∃ z steps, Stop m h s u z c a k steps ∧ CallerState entry z) ∨
    (c a.j < Frames.capacity a.j ∧
      ∃ z steps, Round m h s u z c a k steps 1 ∧ CallerState entry z) := by
  rcases d.dispatch inv r with ⟨z, steps, out⟩ | ⟨room, z, steps, out⟩
  · exact Or.inl ⟨z, steps, out, Stop.callerState out (by have := d.hi; omega) state⟩
  · exact Or.inr ⟨room, z, steps, out, Round.callerState out d.toDemand inv room state⟩

#print axioms Arrival.dispatch_state
end Alias29.U2752.HT3.Launch.Group.Lazy
