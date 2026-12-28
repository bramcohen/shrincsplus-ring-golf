import HT3LiveRightExitSiblingRead
import HT3LiveRightStoredSibling

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from a right entry, the first word of frame 512 is the start address of the first
record, when it was that address in the parent state of the first return. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem RightEntry.exit_sibling {m : Mode} {r s u x : MachineState} {a : BitVec 256} {base : Word}
    (par : HT3.FirstEntry.Parent r s) (e : RightEntry m s u a) (out : TopTwins.Exit u x 0 base) :
    TopSeek.word x (Frames.addr 512) 0 = 0x4bbb50 := by
  have stored := RightEntry.stored_sibling par e
  rw [← TopSeek.first_eq] at stored ⊢
  unfold TopSeek.first at stored ⊢
  rw [e.exit_sibling_read out]
  exact stored

#print axioms RightEntry.exit_sibling
end Alias29.U2752.HT3.Launch
