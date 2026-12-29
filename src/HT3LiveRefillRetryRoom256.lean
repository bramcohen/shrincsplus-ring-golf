import HT3LiveRefillRetryLeftFinish

/-! Statement and proofs; built by the lead before landing.

After a memory step that changes only the frame 128 word at offset 24, the left list at frame 256 still ends below its frame limit. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem Refill.retry_room256 {p y : MachineState} (r : Refill p)
    (keep : ∀ i, i ≠ Frames.addr 128 + 24 → y.getMem i = p.getMem i) :
    (TopSeek.word y (Frames.addr 256) 4).toNat < (((Frames.limit 256 (Frames.lists 256)).truncate 32).zeroExtend 64).toNat := by
  rw [r.retry_left_finish keep]
  decide +kernel

#print axioms Refill.retry_room256
end Alias29.U2752.HT3.Launch.Group
