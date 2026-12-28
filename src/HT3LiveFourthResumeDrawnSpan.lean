import HT3LiveFourthExitDrawnSpan
import TopSeekRows

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, a register nine that holds the frame register addresses a full 64-byte span. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_drawn_x9 {m : Mode} {h : Hash} {v u x y : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) (draw : y.getReg .x9 = x.getReg .x4) :
    TopSeek.Span (y.getReg .x9) 64 := by
  rw [draw]
  exact e.fourth_exit_drawn_span out

#print axioms FreshEntry.fourth_exit_drawn_x9
end Alias29.U2752.HT3.Launch
