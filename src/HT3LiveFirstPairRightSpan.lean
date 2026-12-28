import HT3LaunchCompare2752
import TopHashCode

/-! Statement and proofs; built by the lead before landing.

After the first pair, the right register is the start of a valid 16-byte span. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

theorem FirstPair.right_span {m : Mode} {s t : MachineState} (r : FirstPair m s t) :
    TopHash.Span (t.getReg .x18) 16 := by
  rw [r.right]
  constructor <;> decide

#print axioms FirstPair.right_span
end Alias29.U2752.HT3.Launch
