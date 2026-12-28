import HT3LaunchAppend2752
import HT3LaunchLazyTwins2752

/-! Statement and proofs; built by the lead before landing.

The step count of the twin scan over n older records is at most seven per record plus five. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

theorem scanSteps_le (v : MachineState) (n : Nat) : scanSteps v n ≤ 7*n+5 := by
  unfold scanSteps
  have := TopTwins.scanCost_bound v 0 n
  omega

#print axioms scanSteps_le
end Alias29.U2752.HT3.Launch.Group
