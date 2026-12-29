import HT3LiveThirdLabelAtFourthStore
import HT3LiveEmptyExitMemory

/-! Statement and proofs; built by the lead before landing.

After the twin scan exits from the fourth fresh entry, the label of the third record is still zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem FreshEntry.exit_third_label_zero {m : Mode} {h : Hash} {s v u x : MachineState}
    {k : Nat} {a : BitVec 256} {base : Word} (f : FourthSeek m h s v k)
    (e : FreshEntry m h v u (Frames.addr 515) 0x4bbf88 a)
    (out : TopTwins.Exit u x 0 base) : TopSeek.label x 0x4bbe20 = 0 := by
  have z := e.third_label_zero f
  have ne : (0x4bbe38 : Word) ≠ u.getReg .x4 := by
    rw [e.frame]; decide +kernel
  have ex : TopSeek.label x 0x4bbe20 = (extractWord32 (x.getMem 0x4bbe38) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  have eu : TopSeek.label u 0x4bbe20 = (extractWord32 (u.getMem 0x4bbe38) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  rw [ex, out.zero_exit_mem 0x4bbe38 ne, ← eu]
  exact z

#print axioms FreshEntry.exit_third_label_zero
end Alias29.U2752.HT3.Launch
