import HT3LaunchRefill1282752
import HT3LaunchLeftCompareState
import HT3Workspace2752

/-! Statement and proofs; built by the lead before landing.

The 128 pair comparison carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Pair128.callerState {m : Mode} {entry s u w : MachineState} (p : Pair128 m s u w)
    (a : CallerState entry u) : CallerState entry w :=
  p.compared.callerState (by decide) a

#print axioms Pair128.callerState
end Alias29.U2752.HT3.Launch.Group
