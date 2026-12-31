import HT3LaunchVisitFullState
import HT3LaunchAskingFullFinished
import HT3LaunchLazyPersistent2752

/-! Statement and proofs; built by the lead before landing.

A lazy ask at the bottom of the heap finishes with its terminal counts and carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Frames (capacity)
variable {m : Mode} {h : Hash} {s : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem Asking.persistent_state {entry u : MachineState} {c : Nat → Nat} {a : Draw}
    (ask : Asking m u c a) (lo : 206 ≤ a.j) (inv : Inventory s u c)
    (r : Loaded m h seed ra sp s) (state : CallerState entry u) :
    ∃ z d n draws pairs, Finished m h s u z c d a n draws pairs ∧ BottomExit m s z d a.j pairs ∧
      CallerState entry z := by
  rcases ask.pick lo inv r with ⟨full,z,run,keep,here,frame⟩ | ⟨t,x,p⟩
  · obtain ⟨z,fin,exit,st⟩ := ask.full_finished_state lo inv r full state
    exact ⟨z,c,22,0,0,fin,exit,st⟩
  obtain ⟨z,y,b,v⟩ := p.visit ask lo inv r
  rcases v.result with ⟨rfl,_,next⟩ | ⟨rfl,_⟩
  · have advance := v.work 1 ask.root
    rw [post,bump.zero] at advance
    have fuel := v.fuel
    obtain ⟨f,d,n,draws,pairs,out,last,st⟩ :=
      next.persistent_state lo advance.inventory r (v.full_callerState ask state)
    exact ⟨f,d,_,_,pairs,v.prepend ask out,last,st⟩
  exact ⟨z,_,_,1,1,v.finish ask,v.exit ask,v.full_callerState ask state⟩
termination_by free c a
decreasing_by omega

#print axioms Asking.persistent_state
end Alias29.U2752.HT3.Launch.Group.Lazy
