import HT3LazyCross261Start
import HT3LazyCross261LimitWord
import HT3LazyCross261Node
import HT3LazyDown261Room

/-! Statement and proofs; built by the lead before landing.

The row of frame 261 is open under the right writes of the middle writes at frame 130: the frame is in
range, its start, limit and child words are untouched and the list has room. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false

theorem cross261_open : openRow (rightWrites (middle upperWrites 130) 261) 261 :=
  ⟨by decide, by decide, cross261_start_clean, cross261_limit_clean, cross261_node_clean,
    Frames.room261⟩

#print axioms cross261_open
end Alias29.U2752.HT3.Launch.Group
