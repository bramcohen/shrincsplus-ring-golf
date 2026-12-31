import SaltReaderLimb
import HonestSaltWire
namespace Alias29.U2752.SaltReader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false
open Alias29.Contest.SaltWire
def salt (z : Bytes 2752) (p n q m : Nat) : Salt :=
 (z.extractLsb' q m ++ z.extractLsb' p n).toNat
def lowCode (p n q : Nat) := collect p (min n 64) q (64-n)
def highCode (p n q m : Nat) :=
 collect (p + min n 64) (n-64) (q + (64-n)) (m-(64-n))
variable (z : Bytes 2752) {p n q m : Nat}
private theorem value (total : n+m = 92) :
  (salt z p n q m).val = (z.extractLsb' q m ++ z.extractLsb' p n).toNat := by
 rw [salt, ZMod.val_natCast, Nat.mod_eq_of_lt]
 rw [show 92 = m+n by omega]
 exact BitVec.isLt _
theorem low (total : n+m = 92) :
  limb z p (min n 64) q (64-n) = BitVec.ofNat 64 (salt z p n q m).val := by
 have eq : limb z p (min n 64) q (64-n) =
   (z.extractLsb' q m ++ z.extractLsb' p n).extractLsb' 0 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append,
   limb, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases l : i < n
  · rw [if_pos (by omega), if_pos l, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp [l, hi]
  · rw [if_neg (by omega), if_neg l, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    rw [show min n 64 = n by omega]
    simp [show i-n < 64-n by omega, show i-n < m by omega]
 rw [eq, value z total]
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, BitVec.toNat_ofNat]
theorem high (total : n+m = 92) :
  limb z (p + min n 64) (n-64) (q + (64-n)) (m-(64-n)) =
   BitVec.ofNat 64 ((salt z p n q m).val / 2^64) := by
 have eq : limb z (p + min n 64) (n-64) (q + (64-n)) (m-(64-n)) =
   (z.extractLsb' q m ++ z.extractLsb' p n).extractLsb' 64 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
   limb, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases l : 64+i < n
  · rw [if_pos (by omega), if_pos l, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp [hi, l, show i < n-64 by omega, show min n 64 = 64 by omega, Nat.add_assoc]
  · rw [if_neg (by omega), if_neg l, BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
    simp only [show q + (64-n) + (i-(n-64)) = q + (64+i-n) by omega,
     show i-(n-64) < m-(64-n) ↔ 64+i-n < m by omega]
 rw [eq, value z total]
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
def code (p n q m : Nat) : Code := highCode p n q m ++
 ([0x000e0493] ++ (lowCode p n q ++ [0x000e0413]))
#print axioms low
#print axioms high
end Alias29.U2752.SaltReader
