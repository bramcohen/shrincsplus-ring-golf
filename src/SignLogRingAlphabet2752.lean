import SignLogRingGroups2752
import Uniform2754CallsTrace

/-! Use alphabet validity to bound each stored digit. See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Images.Fields (merge4 nib)
open Uniform2754.Calls (cap)
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

def unpack (a i : ℕ) : Word := (BitVec.ofNat 16 (Alphabet.word a i)).zeroExtend 64

theorem unpack_nat (a i : ℕ) : (unpack a i).toNat = Alphabet.word a i := by
  have small : Alphabet.word a i < 2^16 := Nat.mod_lt _ (by decide : 0 < 65536)
  rw [unpack,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,
    Nat.mod_eq_of_lt (by omega)]

theorem four_nat (a i k : ℕ) :
    (four (unpack a i) k).toNat = Alphabet.digit (Alphabet.word a i) k := by
  rw [four,nib,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_and,
    BitVec.toNat_ushiftRight,unpack_nat,Nat.shiftRight_eq_div_pow,pow_mul]
  have mask (z : ℕ) : z &&& (15#64).toNat = z%16 := Nat.and_two_pow_sub_one_eq_mod _ 4
  rw [mask,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem guard_nat (a i : ℕ) :
    (((unpack a i >>> (8:Nat)) &&& 31#64).truncate 8).toNat ≤ Alphabet.word a i / 256 := by
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_and,
    BitVec.toNat_ushiftRight,unpack_nat,Nat.shiftRight_eq_div_pow]
  exact (Nat.mod_le _ _).trans Nat.and_le_left

variable {a b i j c d p q k : ℕ}

theorem valid_four (ok : Alphabet.valid c p (Alphabet.word a i)) (hk : k < 4) :
    (four (unpack a i) k).toNat ≤ c := by
  rw [four_nat]
  obtain ⟨h0,h1,h2,h3,_⟩ := ok
  interval_cases k <;> assumption

def limit (i : ℕ) := if i = 46 then 22 else cap i

theorem group_bound (old : Word) (x : Alphabet.valid c p (Alphabet.word a i))
    (y : Alphabet.valid d q (Alphabet.word b j)) (hk : k < 8) :
    (extractByte (merge4 (merge4 old (unpack a i) 0 false) (unpack b j) 4 false) k).toNat ≤
      if k < 4 then c else d := by
  rw [ordinary_bytes _ _ _ _ hk]
  split
  · exact valid_four x (by omega)
  · exact valid_four y (by omega)

theorem end_bound (old : Word) (x : Alphabet.valid 7 12 (Alphabet.word a i))
    (y : Alphabet.validGuard (Alphabet.word b j)) (hk : k < 7) :
    (extractByte (merge4 (merge4 old (unpack b j) 4 true) (unpack a i) 0 false) k).toNat ≤
      limit (40+k) := by
  rw [end_bytes _ _ _ _ hk]
  split
  next small =>
    rw [show limit (40+k) = 7 by unfold limit cap;split_ifs <;> omega]
    exact valid_four x small
  next big =>
    obtain ⟨h0,h1,h2,_⟩ := y
    split
    next low =>
      rw [four_nat]
      obtain rfl|rfl : k = 4 ∨ k = 5 := by omega
      · exact h0
      · exact h1.trans (by decide : 13 ≤ 35)
    next high =>
      rw [show k = 6 by omega]
      exact (guard_nat b j).trans h2

#print axioms unpack_nat
#print axioms four_nat
#print axioms guard_nat
#print axioms valid_four
#print axioms group_bound
#print axioms end_bound
end Alias29.U2752.SignerLog.Scan.TargetStages.RingDigits
