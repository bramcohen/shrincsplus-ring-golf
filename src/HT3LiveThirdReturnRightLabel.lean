import HT3LiveThirdEntryRightLabel
import HT3LaunchFourth2752

/-! Statement and proofs; built by the lead before landing.

The third return keeps the label word of the right partner record as before the third entry. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.right_label {m : Mode} {h : Hash} {s v u w : MachineState} {j : Nat}
    (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j) :
    TopSeek.label w 0x4bbcb8 = TopSeek.label v 0x4bbcb8 := by
  have h1 : TopSeek.label w 0x4bbcb8 = TopSeek.label u 0x4bbcb8 := by
    unfold TopSeek.label TopSeek.word
    rw [b.keep (0x4bbcb8 + alignToDword (BitVec.ofNat 64 24)) (by decide +kernel)
      (by decide +kernel)]
  exact h1.trans e.right_label

#print axioms ThirdReturn.right_label
end Alias29.U2752.HT3.Launch
