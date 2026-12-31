import HT3LazyDown263Start
import HT3LazyDown263LimitWord
import HT3LazyDown263Node
import HT3LazyDown263Room

/-! Statement and proofs; built by the lead before landing.

The row of frame 263 is open under the middle writes of frame 131: the frame is in range, its start, limit and child words are untouched and the list has room. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem down263_open :
    openRow (middle (across (parentWrites 130 ++ (pairWrites 261 ++ middle upperWrites 130)) 65) 131) 263 :=
  ⟨by decide, by decide, down263_start_clean, down263_limit_clean, down263_node_clean,
    Frames.room263⟩

#print axioms down263_open
end Alias29.U2752.HT3.Launch.Group
