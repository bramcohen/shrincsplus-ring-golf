import HT3LaunchLazyEntry2752
import HT3LaunchCallerDescend

/-! Statement and proofs; built by the lead before landing.

A lazy scan entry carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem AtScan.callerState {m : Mode} {entry u y : MachineState} {a : Draw}
    (b : AtScan m u y a) (state : CallerState entry u) : CallerState entry y :=
  state.descend b.toKept

#print axioms AtScan.callerState
end Alias29.U2752.HT3.Launch.Group.Lazy
