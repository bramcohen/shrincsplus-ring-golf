import VerifierCopyHigh
import DivideMem
import Alias29ReadWords
import ReadBufferExt

/-! Interpret the 204 destination bytes as the initial dividend of
the verifier's high-strip division. No validity condition on the
signature bytes is needed. -/
namespace Alias29.U2752.Verifier.CopyHigh
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open DivideMem ImageUnpack
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 25000

variable {s t : MachineState} {sig : Bytes 2752}

/-- Each of the three typed verifier buffers is below the scratch space. -/
theorem Copied.inputs (a : Copied s t 204) : readInputs .verify t = readInputs .verify s := by
  have eq (base n : Nat) (lo : base + n ≤ 0x6000) :
      readBuffer t base n = readBuffer s base n := by
    apply readBuffer_eq_of_bytes
    intro j hj
    rw [a.outside _ (.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
    exact readBuffer_getByte_eq s base n j hj
  simp only [readInputs, eq 48 32 (by decide), eq 32 16 (by decide), eq 80 2752 (by decide)]
  rfl

private theorem source_byte (buf : readBuffer s 80 2752 = sig) (j : Nat) :
    byte s j = sig.extractLsb' (8 * (2549 + j)) 8 := by
  unfold byte
  split
  · rename_i hj
    rw [src, show 2629 + j = 80 + (2549 + j) by omega,
      readBuffer_getByte_eq s 80 2752 (2549 + j) (by omega), buf]
  · rename_i hj
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have outside : 8 * 2752 ≤ 8 * (2549+j) + i := by omega
    change (0#8).getLsbD i = _
    rw [BitVec.getLsbD_zero, BitVec.getLsbD_extractLsb', BitVec.getLsbD_of_ge _ _ outside,
      Bool.and_false]

/-- Limb 50 has only 24 bits from the supplied signature. Extraction
beyond its end and the loop's final store both supply zeros. -/
theorem Copied.limb (a : Copied s t 204) (buf : readBuffer s 80 2752 = sig)
    (i : Nat) (hi : i < 51) :
    t.getWord32 (addrOf 0x6000 i) = sig.extractLsb' (8*2549 + 32*i) 32 := by
  unfold addrOf
  apply Images.word32 _ _ _ (by omega) (by omega)
  intro j hj
  rw [Nat.add_assoc, ← dst, a.high _ (by omega), source_byte buf]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb',
    decide_eq_true (show 8*j+k < 32 by omega), Bool.true_and,
    show 8*(2549+(4*i+j))+k = 8*2549+32*i+(8*j+k) by omega]

theorem Copied.limbs (a : Copied s t 204) (buf : readBuffer s 80 2752 = sig)
    (n : Nat) (hn : n ≤ 51) :
    memLimbs t 0x6000 n = limbsBE (2^32) n (sig.toNat / 256^2549) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [memLimbs_succ, limbsBE_succ, ih (by omega), a.limb buf n hn, BitVec.extractLsb'_toNat,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_add, Nat.pow_mul 2 8,
      Nat.pow_mul 2 32]

/-- The dividend fits the 51-limb span, with eight bits to spare. -/
theorem high_bound (sig : Bytes 2752) : sig.toNat / 256^2549 < 2^1624 := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 256^2549)).mpr
  change sig.toNat < 2^22016
  exact sig.isLt

theorem Copied.value (a : Copied s t 204) (buf : readBuffer s 80 2752 = sig) :
    valB (2^32) (memLimbs t 0x6000 51) = sig.toNat / 256^2549 := by
  rw [a.limbs buf 51 le_rfl, val_limbsBE, Nat.mod_eq_of_lt]
  exact (high_bound sig).trans (by decide)

end Alias29.U2752.Verifier.CopyHigh
