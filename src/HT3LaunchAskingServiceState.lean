import HT3LaunchAskingPersistentState
import HT3LaunchLazyService2752

/-! Statement and proofs; built by the lead before landing.

A lazy ask at the bottom of the heap ends in a service with terminal counts and carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem Asking.service_state {entry u : MachineState} {c : Nat → Nat} {a : Draw}
    (ask : Asking m u c a) (lo : 206 ≤ a.j) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) (state : CallerState entry u) :
    ∃ z d n draws pairs, Service m h s u z c d a.j n draws pairs ∧ CallerState entry z := by
  obtain ⟨z,d,n,draws,pairs,b,out,st⟩ := ask.persistent_state lo inv r state
  have start (i : Nat) (_ : Away a.j i) : Work m h s u u c c i 0 0 :=
    Work.ordinary inv (.refl _) ⟨fun _ _ => rfl,rfl⟩
  exact ⟨z,d,_,_,_,b.extend lo ask.hi out start (by decide) (.inl rfl),st⟩

#print axioms Asking.service_state
end Alias29.U2752.HT3.Launch.Group.Lazy
