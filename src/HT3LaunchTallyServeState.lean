import HT3LaunchRequestServeState
import HT3LaunchLazyTally2752

/-! Statement and proofs; built by the lead before landing.

An active tally serves its next bottom request and keeps the caller state of the launch. -/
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
variable {m : Mode} {h : Hash} {s u : MachineState} {seed : BitVec 128} {ra sp : Word}
  {c d : Nat → Nat} {j n draws pairs x y : Nat} {start : MachineState}

theorem Tally.serve_state {entry : MachineState}
    (p : Tally m h s start u c d j n draws pairs x y false) (r : Request m u d j)
    (l : Loaded m h seed ra sp s) (state : CallerState entry u) :
    ∃ z e i k hits, Service m h s u z d e j i k hits ∧
      Tally m h s start z c e j (n+i) (draws+k) (pairs+hits) x y (hits == 0) ∧
      CallerState entry z := by
  obtain ⟨z,e,i,k,hits,out,state'⟩ := r.serve_state p.inventory l state
  exact ⟨z,e,i,k,hits,out,p.add out,state'⟩

#print axioms Tally.serve_state
end Alias29.U2752.HT3.Launch.Group.Lazy
