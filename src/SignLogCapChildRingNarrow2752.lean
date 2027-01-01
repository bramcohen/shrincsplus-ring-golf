import SignLogRingLimit2752

/-! Establish the digit bounds directly from the stored decoder words.
See SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Alias29.Images
open Alias29.Images.Fields (Mem seq1)
open Alias29.U2752.Signer.Scan.Stores.RingMeta (digitAt)
open Uniform2754.Calls (cap)
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000


open Alias29.Images.Fields (merge4)

theorem endNarrow (old : Word) {a i b j : ℕ} (_x : Alphabet.valid 7 12 (Alphabet.word a i))
    (y : Alphabet.validGuard (Alphabet.word b j)) :
    (extractByte (merge4 (merge4 old (unpack b j) 4 true) (unpack a i) 0 false) 5).toNat ≤ 13 := by
  rw [end_bytes _ _ _ _ (by decide),if_neg (by decide),if_pos (by decide),four_nat]
  exact y.2.1

theorem seqNarrow (m : Mem) (u v : ℕ) :
    (extractByte (seq1 m u v 5160) 5).toNat ≤ 13 := by
  exact endNarrow (m 5160)
      (Alphabet.lastOK (v/1445/1445/1445/1445/1445/1445/2025/2025%2025) (Nat.mod_lt (v/1445/1445/1445/1445/1445/1445/2025/2025) (by decide)))
      (Alphabet.guardOK (u/255/255%255) (Nat.mod_lt (u/255/255) (by decide)))

theorem decoderNarrow {s : MachineState} (base : s.getReg .x2 = 0x18d0)
    (cs : FieldConstants s) : ((decode s).getByte (digitAt 45)).toNat ≤ 13 := by
  have lo : (alignToDword (digitAt 45)).toNat < 5168 := by decide
  have c := cs.keep (t := pre s) (fun q h => pre_frame base q (.inr h))
  rw [MachineState.getByte,after_frame base _ lo,MachineState.getMem,
    Fields.collect 0x16dc (pre s) c.alphabet c.divisor]
  exact seqNarrow _ _ _

end Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
