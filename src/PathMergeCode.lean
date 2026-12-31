import Alias29Query
import Alias29StartBase
namespace Alias29.U2752.PathMerge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
set_option autoImplicit false
set_option maxRecDepth 6000
structure Pair where
 header : BitVec 40
 indexWord : Word
 left : BitVec 129
 right : BitVec 129
def high (x : BitVec 129) : Nat := if x.getLsbD 128 then 1 else 0
def Pair.words (p : Pair) : Nat → Word
 | 0 => BitVec.ofNat 64 (p.header.toNat + (high p.left + 2 * high p.right) * 2^40)
 | 1 => p.indexWord
 | 2 => p.left.extractLsb' 0 64
 | 3 => p.left.extractLsb' 64 64
 | 4 => p.right.extractLsb' 0 64
 | 5 => p.right.extractLsb' 64 64
 | _ => 0
def Pair.query (p : Pair) : Query := mkQuery 1 le_rfl p.words
def circuit (kind layer word1 idx1 idx2 step : Nat) (l r : BitVec 129) : Pair :=
 ⟨BitVec.ofNat 40 (kind % 16 * 2^8 + layer % 16 * 2^12 + idx1 % 4096 * 2^16 +
   idx2 % 32 * 2^28 + step % 128 * 2^33), BitVec.ofNat 64 word1, l, r⟩
theorem circuit_header (kind layer word1 idx1 idx2 step : Nat) (l r : BitVec 129) :
  (circuit kind layer word1 idx1 idx2 step l r).words 0 =
   BitVec.ofNat 64 (kind % 16 * 2^8 + layer % 16 * 2^12 + idx1 % 4096 * 2^16 +
    idx2 % 32 * 2^28 + step % 128 * 2^33 + (high l + 2*high r) % (2^24) * 2^40) := by
 have small : high l + 2 * high r < 2^24 := by unfold high; split <;> split <;> decide
 simp only [circuit, Pair.words, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
 rw [Nat.mod_eq_of_lt (by omega : kind % 16 * 2^8 + layer % 16 * 2^12 +
  idx1 % 4096 * 2^16 + idx2 % 32 * 2^28 + step % 128 * 2^33 < 2^40)]
def upper (a : BitVec 256) : Word :=
 (((a.extractLsb' 64 64) <<< (8 : Nat)) >>> (8 : Nat)) |||
  (rv64_remu (a.extractLsb' 128 64) 131#64 <<< (56 : Nat))
def parent (a : BitVec 256) : BitVec 128 := upper a ++ a.extractLsb' 0 64
theorem parent_value (a : BitVec 256) :
  (parent a).toNat = (a.extractLsb' 0 120).toNat +
   ((a.extractLsb' 128 64).toNat % 131) * 2^120 := by
 have up : (upper a).toNat = (a.extractLsb' 64 64).toNat % 2^56 +
   ((a.extractLsb' 128 64).toNat % 131) * 2^56 := by
  have q : (rv64_remu (a.extractLsb' 128 64) 131#64).toNat =
    (a.extractLsb' 128 64).toNat % 131 := rv64_remu_toNat _ _ (by decide)
  rw [upper, BitVec.toNat_or, bv_shl_shr_toNat _ _ (by decide), BitVec.toNat_shiftLeft, q,
   Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : (a.extractLsb' 128 64).toNat % 131 * 2^56 < 2^64),
   ← Nat.shiftLeft_eq, nat_lor_eq_add_of_shift (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]
 have low : (a.extractLsb' 0 120).toNat =
   (a.extractLsb' 0 64).toNat + ((a.extractLsb' 64 64).toNat % 2^56) * 2^64 := by
  simp only [BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
   pow_zero, Nat.div_one]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 56 ≤ 64))]
  omega
 rw [parent, BitVec.toNat_append, Nat.or_comm, nat_lor_eq_add_of_shift (a.extractLsb' 0 64).isLt,
  up, low]
 omega
def prepare : List (BitVec 32) := [
 0x00001337, 0x00189393, 0x00e3e3b3, 0x02839393, 0x00a3e3b3,
 0x00733023, 0x00b33423, 0x00c33823, 0x00d33c23, 0x02f33023, 0x03033423,
 0x02033823, 0x02033c23, 0x00030513, 0x04000593, 0x04030613, 0x00000293]
def reduce : List (BitVec 32) := [
 0x00063503, 0x00863583, 0x01063303, 0x08300393, 0x02737333,
 0x00859593, 0x0085d593, 0x03831313, 0x0065e5b3, 0x00000613]
shrincs_block pre := symRun {} prepare 0x1000#64 18
shrincs_block post := symRun {} reduce 0x1000#64 11
#print axioms circuit_header
#print axioms parent_value
end Alias29.U2752.PathMerge
