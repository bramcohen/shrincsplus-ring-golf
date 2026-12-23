import GetByteWriteNe
import BufferRoundEnd

/-! UNTESTED. Range form of byte noninterference: a byte outside the whole words that
`writeBytesAsWords` touches, that is before the base or at or past the rounded end, keeps its
value. An empty write touches nothing. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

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
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, hsrc] at h1
    rw [Nat.mod_eq_of_lt (by omega : 8 * 0 < 2 ^ 64)] at h1
    omega

#print axioms getByte_writeBytesAsWords_ne_range
end ShrincsGolfCandidate.S2795.Machine.Base
