import HT3LiveRightExitSibling
import HT3LiveRightExitSiblingAddress

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, the first word of the frame at the frame register with bit 6
flipped is the start address of the first record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.return_sibling {m : Mode} {r s u x : MachineState} {a : BitVec 256} {base : Word}
    (par : HT3.FirstEntry.Parent r s) (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) :
    TopSeek.word x (x.getReg .x4 ^^^ 64) 0 = 0x4bbb50 := by
  rw [e.exit_sibling_address out]
  exact RightEntry.exit_sibling par e out

#print axioms RightEntry.return_sibling
end Alias29.U2752.HT3.Launch
