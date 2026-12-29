import HT3LaunchInsert1282752

/-! Statement and proofs; built by the lead before landing.

The insertion at frame 128 leaves the label of the right partner record of frame 257 as it was. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem Insert128.label_keep {m : Mode} {h : Hash} {s t u w x : MachineState}
    (a : Insert128 m h s t u w x) : TopSeek.label x 0x4bbcb8 = TopSeek.label u 0x4bbcb8 := by
  have eq : x.getMem 0x4bbcd0 = u.getMem 0x4bbcd0 :=
    a.join.keep 0x4bbcd0 (by decide +kernel) (by decide +kernel) (.inr (by decide +kernel))
      (.inr (by decide +kernel))
  have ex : TopSeek.label x 0x4bbcb8 = (extractWord32 (x.getMem 0x4bbcd0) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  have eu : TopSeek.label u 0x4bbcb8 = (extractWord32 (u.getMem 0x4bbcd0) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  rw [ex, eu, eq]

#print axioms Insert128.label_keep
end Alias29.U2752.HT3.Launch
