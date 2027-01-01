import HT3LaunchMatched2752
import HT3LaunchGroupFour2752

/-! Statement and proofs; built by the lead before landing.

The cursor word of frame 131 is untouched across the parent writes of frame 130, the pair writes of frame 261
and the middle writes. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem down131_cursor :
    untouched (across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) (addr 131 + 24) := by
  unfold untouched
  decide +kernel

#print axioms down131_cursor
end Alias29.U2752.HT3.Launch.Group
