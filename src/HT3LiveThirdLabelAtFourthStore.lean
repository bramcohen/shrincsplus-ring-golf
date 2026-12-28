import HT3LiveThirdRecordLabel
import HT3LiveFourthThirdLabelRead

/-! Statement and proofs; built by the lead before landing.

After a fresh entry of the fourth tip, the label of the third record is still zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.third_label_zero {m : Mode} {h : Hash} {s v u : MachineState} {k : Nat}
    {a : BitVec 256} (f : FourthSeek m h s v k)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a) : TopSeek.label u 0x4bbe20 = 0 := by
  have z := f.record.zero_label
  have eu : TopSeek.label u 0x4bbe20 = (extractWord32 (u.getMem 0x4bbe38) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  have ev : TopSeek.label v 0x4bbe20 = (extractWord32 (v.getMem 0x4bbe38) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  rw [eu, e.fourth_third_label_read, ← ev]
  exact z

#print axioms FreshEntry.third_label_zero
end Alias29.U2752.HT3.Launch
