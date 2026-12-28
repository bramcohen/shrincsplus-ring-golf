import HT3LaunchCompare2752
import TopHashCode

/-! Statement and proofs; built by the lead before landing.

After the first pair, the frame register is the start of a valid 64-byte span. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

theorem FirstPair.node_span {m : Mode} {s t : MachineState} (r : FirstPair m s t) :
    TopHash.Span (t.getReg .x4) 64 := by
  rw [r.frame]
  constructor <;> decide

#print axioms FirstPair.node_span
end Alias29.U2752.HT3.Launch
