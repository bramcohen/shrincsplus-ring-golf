import HT3LazyCross261Cursor
import HT3LazyCross261Open

/-! Statement and proofs; built by the lead before landing.

Frame 261 can be crossed under the tip writes at frame 522 and the middle writes of frame 130. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem cross261_ready : canCross (Frames.addr 522 :: middle upperWrites 130) 261 :=
  ⟨cross261_cursor, cross261_open⟩

#print axioms cross261_ready
end Alias29.U2752.HT3.Launch.Group
