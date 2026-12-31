import HT3LaunchLazySearch2752
import HT3WorkspaceFrame

/-! Statement and proofs; built by the lead before landing.

A saved lazy search state keeps every caller address, as long as its frame slot is in range. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Saved.callerFrame {u t : MachineState} {a : Draw} (b : Saved u t a) (hj : a.j ≤ 824) :
    CallerFrame u t := by
  intro q hq
  exact b.keep q (hq.cursor hj)

#print axioms Saved.callerFrame
end Alias29.U2752.HT3.Launch.Group.Lazy
