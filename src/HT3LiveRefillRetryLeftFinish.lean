import HT3LaunchRefill2752

/-! Statement and proofs; built by the lead before landing.

After a memory step that changes only the frame 128 word at offset 24, the left list at frame 256 is unchanged at offset 4. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Refill.retry_left_finish {p y : MachineState} (r : Refill p)
    (keep : ∀ i, i ≠ Frames.addr 128 + 24 → y.getMem i = p.getMem i) :
    (TopSeek.word y (Frames.addr 256) 4).toNat = 0x48f470 := by
  have h := r.leftEnd
  unfold TopSeek.word at h ⊢
  rw [keep _ (by decide)]
  exact h

#print axioms Refill.retry_left_finish
end Alias29.U2752.HT3.Launch.Group
