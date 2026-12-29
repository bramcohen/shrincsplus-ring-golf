import HT3LiveThirdStoredParent
import HT3LiveThirdExitFrame
import HT3LiveThirdExitParentRead

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the third entry, the parent field of the frame register is the frame 257 address. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.exit_parent {m : Mode} {h : Hash} {s v u x : MachineState} {base : Word}
    (e : ThirdEntry m h s v u) (out : TopTwins.Exit u x 0 base) :
    TopSeek.field x 20 = Frames.addr 257 := by
  have h16 : Frames.addr 514 + alignToDword (BitVec.ofNat 64 20) = Frames.addr 514 + 16 := by
    decide +kernel
  have same : TopSeek.word x (Frames.addr 514) 20 = TopSeek.word u (Frames.addr 514) 20 := by
    unfold TopSeek.word
    rw [h16, e.exit_parent_read out]
  unfold TopSeek.field
  rw [e.exit_frame out]
  exact same.trans e.stored_parent

#print axioms ThirdEntry.exit_parent
end Alias29.U2752.HT3.Launch
