import HT3LaunchAskingFullState

/-! Statement and proofs; built by the lead before landing.

A full child branch out of a lazy ask is a finished zero-pair search that exits blocked and carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Asking.full_finished_state {m : Mode} {h : Hash} {entry s u : MachineState}
    {seed : BitVec 128} {ra sp : Word} {c : Nat → Nat} {a : Draw} (p : Asking m u c a)
    (lo : 206 ≤ a.j) (inv : Inventory s u c) (r : Loaded m h seed ra sp s)
    (full : c a.child = 5) (state : CallerState entry u) :
    ∃ z, Finished m h s u z c c a 22 0 0 ∧ BottomExit m s z c a.j 0 ∧ CallerState entry z := by
  obtain ⟨z, run, keep, here, frame, blocked, state'⟩ := p.full_state lo inv r full state
  exact ⟨z, ⟨fun _ _ => Work.ordinary inv run keep, rfl, rfl, by decide,
    .inl ⟨rfl, a.child, .inl rfl, full, here, frame⟩⟩, .inl ⟨rfl, blocked⟩, state'⟩

#print axioms Asking.full_finished_state
end Alias29.U2752.HT3.Launch.Group.Lazy
