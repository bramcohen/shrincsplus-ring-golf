import HT3LazyCross130Cursor
import HT3LazyCross130Open

/-! Statement and proofs; built by the lead before landing.

The crossing guard of frame 130 holds after the frame 260 writes, the frame 521 store and the right
tip writes: the cursor word is untouched and the installed row is open. This is the whole of
`canCross W 130` (HT3LaunchGroupSide2752.lean lines 56-57), the conjunction of `cross130_cursor` and
`cross130_open`, for `W = parentWrites 260 ++ (addr 521 :: rightWrites upperWrites 260)`. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Frames (addr)
open TopSeek
set_option autoImplicit false

theorem cross130_ready :
    canCross (parentWrites 260 ++ (addr 521 :: rightWrites upperWrites 260)) 130 :=
  ⟨cross130_cursor, cross130_open⟩

#print axioms cross130_ready
end Alias29.U2752.HT3.Launch.Group
