import HT3LazyCross130Start
import HT3LazyCross130LimitWord
import HT3LazyCross130Node
import HT3LazyCross130Room

/-! Statement and proofs; built by the lead before landing.

After the crossing from frame 260, the installed frame 130 is an open row: the start, limit and child
link words are untouched by the frame 260 writes and the list address has room. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

theorem cross130_open :
    openRow (across (parentWrites 260 ++ (addr 521 :: rightWrites upperWrites 260)) 130) 130 :=
  ⟨by decide, by decide, cross130_start_clean, cross130_limit_clean, cross130_node_clean,
    Alias29.U2752.HT3.Frames.room130⟩

#print axioms cross130_open
end Alias29.U2752.HT3.Launch.Group
