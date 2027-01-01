import HT3LaunchAskingServiceState
import HT3LaunchArrivalServiceState
import HT3LaunchRequestFullState

/-! Statement and proofs; built by the lead before landing.

Every bottom seek request is served and keeps the caller state of the launch. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

open Frames (capacity)
variable {m : Mode} {h : Hash} {s : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem Request.serve_state {entry u : MachineState} {c : Nat → Nat} {j : Nat}
    (p : Request m u c j) (inv : Inventory s u c) (r : Loaded m h seed ra sp s)
    (state : CallerState entry u) :
    ∃ z d n draws pairs, Service m h s u z c d j n draws pairs ∧ CallerState entry z := by
  have lo := p.lo
  have hi := p.hi
  by_cases room : c j < capacity j
  · obtain ⟨a,rfl,entry⟩ := p.available room
    rcases entry with ask | ⟨resume,balanced,used⟩
    · exact ask.service_state lo inv r state
    · exact resume.service_state lo room balanced used inv r state
  have eq := le_antisymm (inv.lists j (by omega) (by omega)).bound (Nat.le_of_not_lt room)
  obtain ⟨z,out,_,_,st⟩ := p.full_state inv r eq state
  exact ⟨z,c,4,0,0,out,st⟩

#print axioms Request.serve_state
end Alias29.U2752.HT3.Launch.Group.Lazy
