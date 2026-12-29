import HT3LiveFourthExitLabelRead
import HT3LiveFourthRecordLabel

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the label of the fourth record is still zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.fourth_exit_record_label {m : Mode} {h : Hash} {v u x : MachineState}
    {a : BitVec 256} {base : Word} (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) : TopSeek.label x 0x4bbf88 = 0 := by
  have z := e.record.zero_label
  have ex : TopSeek.label x 0x4bbf88 = (extractWord32 (x.getMem 0x4bbfa0) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  have eu : TopSeek.label u 0x4bbf88 = (extractWord32 (u.getMem 0x4bbfa0) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  rw [ex, e.fourth_exit_label_read out, ← eu]
  exact z

#print axioms FreshEntry.fourth_exit_record_label
end Alias29.U2752.HT3.Launch
