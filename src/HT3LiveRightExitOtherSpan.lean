import HT3LiveRightExitSiblingAddress
import TopSeekCode

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, the frame register with bit 6 flipped is the start of a
valid 64-byte span. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.exit_other_span {m : Mode} {s u x : MachineState} {a : BitVec 256} {base : Word}
    (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) :
    TopSeek.Span (x.getReg .x4 ^^^ 64) 64 := by
  rw [e.exit_sibling_address out]
  unfold TopSeek.Span
  decide

#print axioms RightEntry.exit_other_span
end Alias29.U2752.HT3.Launch
