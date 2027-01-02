import Alias29Load
import BufferRoundEnd

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv


theorem getByte_writeBytesAsWords_ne (s : MachineState) (base : Word) (bs : List (BitVec 8))
    (src : Word) (hal : src.toNat % 8 = 0) (m b : Nat) (hb : b < 8)
    (hbound : src.toNat + 8 * m + b < 2 ^ 64)
    (h : ∀ k, 8 * k < bs.length → src + BitVec.ofNat 64 (8 * m) ≠ base + BitVec.ofNat 64 (8 * k)) :
    (s.writeBytesAsWords base bs).getByte (BitVec.ofNat 64 (src.toNat + (8 * m + b))) =
      s.getByte (BitVec.ofNat 64 (src.toNat + (8 * m + b))) := by
  rw [getByte_aligned_eq _ src hal m b hb hbound, getByte_aligned_eq _ src hal m b hb hbound,
    getMem_writeBytesAsWords_ne _ base bs _ h]

theorem getByte_writeBytesAsWords_ne_range (s : MachineState) (base : Nat)
    (bs : List (BitVec 8)) (a : Nat) (hal : base % 8 = 0) (ha : a < 2 ^ 63)
    (hbase : base < 2 ^ 63) (hlen : bs.length < 2 ^ 62)
    (hr : bs.length = 0 ∨ a < base ∨ base + 8 * ((bs.length + 7) / 8) ≤ a) :
    (s.writeBytesAsWords (BitVec.ofNat 64 base) bs).getByte (BitVec.ofNat 64 a) =
      s.getByte (BitVec.ofNat 64 a) := by
  rcases hr with h0 | hr
  · have : bs = [] := List.length_eq_zero_iff.mp h0
    subst this
    unfold MachineState.writeBytesAsWords
    rfl
  · have hsrc : (BitVec.ofNat 64 (8 * (a / 8))).toNat = 8 * (a / 8) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have haddr : BitVec.ofNat 64 a =
        BitVec.ofNat 64 ((BitVec.ofNat 64 (8 * (a / 8))).toNat + (8 * 0 + a % 8)) := by
      rw [hsrc]; congr 1; omega
    rw [haddr]
    apply getByte_writeBytesAsWords_ne _ _ _ _ (by rw [hsrc]; omega) 0 (a % 8)
      (Nat.mod_lt _ (by decide)) (by rw [hsrc]; omega)
    intro k hk heq
    have h1 := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    omega

end ShrincsGolfCandidate.S2795.Machine.Base
