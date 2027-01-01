import HT3LaunchArrivalSavedState
import HT3LaunchAskingPersistentState

/-! Statement and proofs; built by the lead before landing.

An arrival at the saved scan ends in a service carrying the caller state of the launch. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

open Frames (capacity)
variable {m : Mode} {h : Hash} {s : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem Arrival.service_state {entry u : MachineState} {c : Nat → Nat} {a : Draw}
    (p : Arrival m u c a 25) (lo : 206 ≤ a.j) (room : c a.j < capacity a.j)
    (balanced : Balanced c a) (used : 0 < a.seen) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) (state : CallerState entry u) :
    ∃ z d n draws pairs, Service m h s u z c d a.j n draws pairs ∧ CallerState entry z := by
  rcases p.saved_state lo room balanced used inv r state with
    ⟨t,x,_,ask,pre,st⟩ | ⟨t,n,sv,st⟩
  · have inv' : Inventory s t c := (pre 1 (by unfold Away; omega)).inventory
    obtain ⟨z,d,n,draws,pairs,done,exit,st'⟩ := ask.persistent_state lo inv' r st
    obtain ⟨short,left⟩ := p.short lo used inv
    exact ⟨z,d,_,_,_,done.extend lo p.hi exit pre (by omega) (.inr (Nat.le.step left)),st'⟩
  · exact ⟨t,_,n,_,_,sv,st⟩

#print axioms Arrival.service_state
end Alias29.U2752.HT3.Launch.Group.Lazy
