import HT3LaunchFourth2752
import HT3WorkspaceFirst
import HT3LaunchFourthSeekState

/-! Statement and proofs; built by the lead before landing.

The run from the loaders to the seek on frame 515 carries the caller state of the launch forward. -/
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

theorem Loaded.fourth_seek_state {entry : MachineState} (r : Loaded m h seed ra sp s)
    (state : CallerState entry s) :
    ∃ y k, Runs m h s y (312+k) (753+k) 3 ∧ k ≤ 30 ∧ FourthSeek m h s y k ∧
      CallerState entry y := by
  obtain ⟨y,k,path,hk,tip⟩ := r.fourth_seek
  exact ⟨y,k,path,hk,tip,tip.callerState r state⟩

#print axioms Loaded.fourth_seek_state
end Alias29.U2752.HT3.Launch
