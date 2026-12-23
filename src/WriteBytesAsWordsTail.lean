import Alias29Load

/-! UNTESTED. Word-level semantics of `writeBytesAsWords`: the memory word at `base + 8k` is
`bytesToWordLE` of the eight bytes starting at index `8k`, and `bytesToWordLE` zero-pads a short
list. So for a length that is not a multiple of 8 (a 2753-byte signature at offset 80 ends in the
word at 2832 with one byte) the padding bytes of the last word are zero, justified by the
definition and not assumed. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem getMem_writeBytesAsWords_word (k : Nat) : ∀ (s : MachineState) (base : Word)
    (bs : List (BitVec 8)), 8 * k < bs.length → base.toNat + bs.length + 8 < 2 ^ 64 →
    (s.writeBytesAsWords base bs).getMem (base + BitVec.ofNat 64 (8 * k)) =
      bytesToWordLE ((bs.drop (8 * k)).take 8) := by
  induction k with
  | zero =>
    intro s base bs hk hb
    cases bs with
    | nil => simp at hk
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]
      rw [getMem_writeBytesAsWords_ne]
      · rw [MachineState.getMem_setMem_eq]; simp
      · intro k' hk' heq
        simp only [List.length_drop, List.length_cons] at hk' hb
        have h1 := congrArg BitVec.toNat heq
        rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (8 : Word).toNat = 8 from rfl,
          Nat.mod_eq_of_lt (by omega : 8 * k' < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : 8 + 8 * k' < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega)] at h1
        omega
  | succ k ih =>
    intro s base bs hk hb
    cases bs with
    | nil => simp at hk
    | cons b bs' =>
      rw [MachineState.writeBytesAsWords]
      simp only [List.length_cons] at hk hb
      have hbase8 : (base + 8).toNat = base.toNat + 8 := by
        rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
      have haddr : base + BitVec.ofNat 64 (8 * (k + 1)) =
          (base + 8) + BitVec.ofNat 64 (8 * k) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          show (8 : Word).toNat = 8 from rfl]
        omega
      rw [haddr, ih _ (base + 8) _ (by simp; omega) (by simp; omega)]
      rw [List.drop_drop]
      congr 3
      omega

theorem padding_byte_zero (s : MachineState) (base : Word) (bs : List (BitVec 8)) (k j : Nat)
    (hk : 8 * k < bs.length) (hb : base.toNat + bs.length + 8 < 2 ^ 64) (hj : j < 8)
    (hpad : bs.length ≤ 8 * k + j) :
    extractByte ((s.writeBytesAsWords base bs).getMem (base + BitVec.ofNat 64 (8 * k))) j = 0 := by
  rw [getMem_writeBytesAsWords_word k s base bs hk hb, extractByte_bytesToWordLE _ j hj]
  have hnone : ((bs.drop (8 * k)).take 8)[j]? = none := by
    rw [List.getElem?_eq_none]
    simp
    omega
  simp [hnone]

#print axioms padding_byte_zero
end ShrincsGolfCandidate.S2795.Machine.Base
