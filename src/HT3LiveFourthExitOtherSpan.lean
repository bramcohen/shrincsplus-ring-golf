import HT3LiveFourthExitSiblingAddress
import TopSeekRows

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the sibling frame addresses a span of 64 bytes. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_other_span {m : Mode} {h : Hash} {v u x : MachineState}
    {ans : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 ans)
    (out : TopTwins.Exit u x 0 base) : TopSeek.Span (x.getReg .x4 ^^^ 64) 64 := by
  rw [e.fourth_exit_sibling_address out]
  unfold TopSeek.Span
  decide

#print axioms FreshEntry.fourth_exit_other_span
end Alias29.U2752.HT3.Launch
