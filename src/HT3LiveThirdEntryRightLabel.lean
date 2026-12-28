import HT3LaunchThirdStore2752
import TopSeekPartner

/-! Statement and proofs; built by the lead before landing.

The third entry keeps the label word of the right partner record. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdEntry.right_label {m : Mode} {h : Hash} {s v u : MachineState}
    (e : ThirdEntry m h s v u) : TopSeek.label u 0x4bbcb8 = TopSeek.label v 0x4bbcb8 := by
  unfold TopSeek.label TopSeek.word
  rw [e.keep (0x4bbcb8 + alignToDword (BitVec.ofNat 64 24)) (.inr (by decide +kernel))
    (.inl (by decide +kernel))]

#print axioms ThirdEntry.right_label
end Alias29.U2752.HT3.Launch
