import SignLogRingDigitWords2752

/-! Read exactly the digit bytes needed by the metadata loop and guard. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields (seq1 Mem)
open Alias29.U2752.Signer.Scan.Stores.RingMeta (digitAt)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

private def symbol (a i : ℕ) := (BitVec.ofNat 16 (Alphabet.word a i)).zeroExtend 64

theorem seq_bits (m n : Mem) (u v j b : ℕ) (hj : j ≤ 5)
    (hb : b < 64) (last : j = 5 → b < 56) :
    (seq1 m u v (BitVec.ofNat 64 (5120+8*j))).getLsbD b =
      (seq1 n u v (BitVec.ofNat 64 (5120+8*j))).getLsbD b := by
  interval_cases j
  · exact full_word (m 5120) (n 5120)
      (symbol Alphabet.top (u%255))
      (symbol Alphabet.second (u/255%255)) b hb
  · exact full_word (m 5128) (n 5128)
      (symbol Alphabet.middle (v%1445))
      (symbol Alphabet.middle (v/1445%1445)) b hb
  · exact full_word (m 5136) (n 5136)
      (symbol Alphabet.middle (v/1445/1445%1445))
      (symbol Alphabet.middle (v/1445/1445/1445%1445)) b hb
  · exact full_word (m 5144) (n 5144)
      (symbol Alphabet.middle (v/1445/1445/1445/1445%1445))
      (symbol Alphabet.middle (v/1445/1445/1445/1445/1445%1445)) b hb
  · exact full_word (m 5152) (n 5152)
      (symbol Alphabet.last (v/1445/1445/1445/1445/1445/1445%2025))
      (symbol Alphabet.last (v/1445/1445/1445/1445/1445/1445/2025%2025)) b hb
  · exact last_word (m 5160) (n 5160)
      (symbol Alphabet.last (v/1445/1445/1445/1445/1445/1445/2025/2025%2025))
      (symbol Alphabet.guard (u/255/255%255)) b (last rfl)

theorem seq_byte (m n : Mem) (u v i : ℕ) (hi : i < 47) :
    extractByte (seq1 m u v (alignToDword (digitAt i))) (byteOffset (digitAt i)) =
      extractByte (seq1 n u v (alignToDword (digitAt i))) (byteOffset (digitAt i)) := by
  have pos : (digitAt i).toNat = 5120+i := by
    rw [digitAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have off : byteOffset (digitAt i) = i%8 := by rw [byteOffset_eq,pos]; omega
  have al : alignToDword (digitAt i) = BitVec.ofNat 64 (5120+8*(i/8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, pos, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 5120 + 8 * (i / 8) < 2^64)]
    omega
  rw [al,off]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  rw [extractByte_getLsbD,extractByte_getLsbD,
    seq_bits m n u v (i/8) (i%8*8+b) (by omega) (by omega) (by omega)]

#print axioms seq_bits
#print axioms seq_byte
end Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
