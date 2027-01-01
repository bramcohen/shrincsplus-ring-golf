import HT3LaunchFifthLoaded2752
import HT3WorkspaceFirst
import HT3LaunchSecondInsertionState
import HT3LaunchFourthSeekState

/-! Statement and proofs; built by the lead before landing.

The run from the loaders to the seek on frame 516 carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {m : Mode} {h : Hash} {s : MachineState} {seed : BitVec 128} {ra sp : Word}

theorem Loaded.fifth_seek_state {entry : MachineState} (r : Loaded m h seed ra sp s)
    (state : CallerState entry s) :
    ∃ v t u z k, Runs m h s z (603+k) (1485+k) 6 ∧ k ≤ 30 ∧
      Runs m h s u (456+k) (1191+k) 5 ∧ FourthSeek m h s v k ∧ SecondInsertion m h s v t u ∧
      Runs m h u z 147 294 1 ∧ FifthSeek m h s t u z ∧ CallerState entry z := by
  obtain ⟨v,t,u,z,k,all,le,front,a,b,path,out⟩ := r.fifth_seek
  have su := b.callerState (a.callerState r state)
  have stack : z.getReg .x2 = u.getReg .x2 :=
    (out.live.regs .x2 (by simp)).trans (((b.regs .x2 (by simp)).trans a.stack).symm)
  exact ⟨v,t,u,z,k,all,le,front,a,b,path,out,su.move stack out.callerFrame⟩

#print axioms Loaded.fifth_seek_state
end Alias29.U2752.HT3.Launch
