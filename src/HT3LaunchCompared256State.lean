import HT3LaunchRefillCompare2752
import HT3LaunchLeftCompareState
import HT3LaunchRefilledState

/-! Statement and proofs; built by the lead before landing.

The 256-word comparison after a refill carries the caller state of the launch forward. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Compared256.callerState {m : Mode} {h : Hash} {entry s z y t : MachineState} {k : Nat}
    (b : Compared256 m h s z y t k) (a : CallerState entry z) : CallerState entry t :=
  b.result.callerState (by decide) (b.source.callerState a)

#print axioms Compared256.callerState
end Alias29.U2752.HT3.Launch.Group
