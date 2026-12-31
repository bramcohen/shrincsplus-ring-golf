import HT3LaunchParentFields2752
import TopSeekZero

/-! Statement and proofs; built by the lead before landing.

After the zeroing step at frame 128, the right list start at frame 257 is unchanged. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek (word word_eq_getWord32)
open LeafMark (Mode)
set_option autoImplicit false

theorem ParentFields.after_zero_start {u v : MachineState} (f : ParentFields u)
    (back : TopSeek.AfterZero (Frames.addr 128) u v) :
    TopSeek.word v (Frames.addr 257) 0 = 0x48f7f8 := by
  have h := f.start
  unfold TopSeek.word at h ⊢
  rw [back.keep _ (by decide)]
  exact h

#print axioms ParentFields.after_zero_start
end Alias29.U2752.HT3.Launch
