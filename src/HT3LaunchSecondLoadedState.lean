import HT3LaunchSecondLoaded2752
import HT3WorkspaceFirst
import HT3LaunchSecondInsertionState
import HT3LaunchFourthSeekState

/-! Statement and proofs; built by the lead before landing.

The run from the loaders through the second insertion carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {s : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem Loaded.second_insert_state {entry : MachineState} (r : Loaded m h seed ra sp s)
    (state : CallerState entry s) :
    ∃ v w u k, Runs m h s u (456+k) (1191+k) 5 ∧ k ≤ 30 ∧
      Runs m h s v (312+k) (753+k) 3 ∧ FourthSeek m h s v k ∧
      Runs m h v u 144 438 2 ∧ SecondInsertion m h s v w u ∧ CallerState entry u := by
  obtain ⟨v,w,u,k,all,le,front,a,mid,b⟩ := r.second_insert
  exact ⟨v,w,u,k,all,le,front,a,mid,b,b.callerState (a.callerState r state)⟩

#print axioms Loaded.second_insert_state
end Alias29.U2752.HT3.Launch
