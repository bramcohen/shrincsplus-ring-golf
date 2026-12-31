import HT3LaunchLazyRequest2752
import HT3LaunchCallerDescend

/-! Statement and proofs; built by the lead before landing.

A full bottom seek request keeps the caller state of the launch along with its service. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Request.full_state {m : Mode} {h : Hash} {seed : BitVec 128} {ra sp : Word}
    {entry s u : MachineState} {c : Nat → Nat} {j : Nat}
    (p : Request m u c j) (inv : Inventory s u c) (r : Loaded m h seed ra sp s)
    (full : c j = Frames.capacity j) (state : CallerState entry u) :
    ∃ z, Service m h s u z c c j 4 0 0 ∧ Kept u z ∧ z.getReg .x4 = addr j ∧
      CallerState entry z := by
  obtain ⟨z, out, keep, frame⟩ := Request.full p.pc p.frame p.lo p.hi full inv r
  exact ⟨z, out, keep, frame, state.descend keep⟩

#print axioms Request.full_state
end Alias29.U2752.HT3.Launch.Group.Lazy
