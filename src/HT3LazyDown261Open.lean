import HT3LazyDown261Start
import HT3LazyDown261LimitWord
import HT3LazyDown261Node
import HT3LazyDown261Room

/-! Statement and proofs; built by the lead before landing.

The row of frame 261 is open under the middle writes of the upper writes at frame 130: the frame is in
range, its start, limit and child words are untouched and the list has room. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false

theorem down261_open : openRow (middle upperWrites 130) 261 :=
  ⟨by decide, by decide, down261_start_clean, down261_limit_clean, down261_node_clean,
    Frames.room261⟩

#print axioms down261_open
end Alias29.U2752.HT3.Launch.Group
