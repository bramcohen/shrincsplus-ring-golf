import SignLogCapChildSharedWord2752
import SignLogRingWalk2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Stores.RingMeta (Ordinary SameInputs SameRows to_ordinary)
open Issue (Prefix ownerStop)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {s t u v : MachineState} {h : Hash} {d k : ℕ}

theorem sharedMetadata (pc : s.pc = 0x69cc) : ∃ t n, ∀ h, Metadata h s t n := by
  obtain ⟨t,n,run,_,hi,data⟩ := to_ordinary pc
  have start : Direct.inside revealWindows s.pc := by rw [pc]; decide
  have go : ¬ ownerStop s := by unfold ownerStop; rw [pc]; decide
  exact ⟨t,n,fun _ => ⟨Direct.transport reveal_valid start run,
    PathWindow.reveal_prefix (fun _ hx => PathWindow.avoid_owner hx) start go run,hi,data⟩⟩


open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem taggedMetadata (r : Ordinary s t) : RingRows.RecordBound.Shared.Tagged t := by
  unfold RingRows.RecordBound.Shared.Tagged
  have shift : ((s.getMem 4320).toNat <<< 8) % 2^64 =
      ((s.getMem 4320).toNat % 2^56) <<< 8 := by
    rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]
    omega
  rw [r.head,Stores.RingMeta.header,BitVec.toNat_or,BitVec.toNat_shiftLeft,shift,
    show (231#64).toNat = 231 from rfl,Nat.or_comm,
    nat_lor_eq_add_of_shift (by decide : 231 < 2^8)]
  omega

end Alias29.U2752.SignerLog.Scan.TargetStages
