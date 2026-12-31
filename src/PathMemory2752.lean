import InputLayout2752
import Alias29Query
namespace Alias29.U2752.PathMemory
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Wire
set_option autoImplicit false
set_option exponentiation.threshold 22016
def addr (j : Nat) : Word := 80#64 + BitVec.ofNat 64 (8*j)
def word (s : MachineState) (j : Nat) := s.getMem (addr j)
def span (pos len : Nat) : Nat :=
 if len = 0 then 0 else (pos % 64 + len + 63) / 64
def read (s : MachineState) (pos len : Nat) : BitVec len :=
 (packWords (span pos len) (fun i => word s (pos/64+i))).extractLsb' (pos%64) len
variable {pos len : Nat} {s : MachineState} {x : Bytes 2752}
theorem window (bound : pos + len ≤ 22016) : pos/64 + span pos len ≤ 344 := by
 unfold span
 split
 · rw [Nat.add_zero, Nat.div_le_iff_le_mul (by decide)]
   omega
 · rw [← Nat.mul_add_div (by decide : 0 < 64), ← Nat.add_assoc,
    ← Nat.add_assoc, Nat.div_add_mod, Nat.div_le_iff_le_mul (by decide)]
   omega
private theorem covers {i : Nat} (hi : i < len) (pos : Nat) : pos%64+i < 64*span pos len := by
 rw [span, if_neg (by omega)]
 have aux (n : Nat) : n ≤ 64 * ((n+63)/64) := by
  have h := Nat.lt_div_mul_add (a := n+63) (by decide : 0 < 64)
  rw [Nat.mul_comm 64]
  generalize (n+63)/64 = q at *
  omega
 exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) (aux _)
theorem step_index (pos i : Nat) :
  pos/64 + (pos%64+i)/64 = (pos+i)/64 := by
 rw [← Nat.mul_add_div (by decide : 0 < 64), ← Nat.add_assoc, Nat.div_add_mod]
theorem aligned {j : Nat} (hj : j < 344) :
  (addr j).toNat = 80 + 8*j ∧ 80 ≤ (addr j).toNat ∧ (addr j).toNat + 8 ≤ 2832 ∧
   accessValid (addr j) 8 = true := by
 have val : (addr j).toNat = 80 + 8*j := by
  change (BitVec.ofNat 64 80 + BitVec.ofNat 64 (8*j)).toNat = _
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
 have rem : (80 + 8*j)%8 = 0 := by
  rw [Nat.add_mod, Nat.mul_mod_right]
 simp only [val, accessValid, rangeValid, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq, rem, and_true, true_and]
 omega
private theorem packed_word {j k : Nat} (s : MachineState) (hj : j < k)
  (small : 80 + 8*k < 2^64) :
  word s j = (readBuffer s 80 (8*k)).extractLsb' (64*j) 64 := by
 have eq := readBuffer_eq_packWords s 80 k (by decide) small
 change readBuffer s 80 (8*k) = (packWords k (word s)).cast _ at eq
 rw [eq]
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 have hlo := congrArg (fun x : Word => x.getLsbD i) (unpackWord_packWords k (word s) hj)
 simp only [unpackWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast] at *
 exact hlo.symm
theorem at_word (h : readBuffer s 80 2752 = x) {j : Nat} (hj : j < 344) :
  word s j = x.extractLsb' (64*j) 64 := by
 have eq := packed_word s hj (by decide)
 rw [show 8 * 344 = 2752 by decide, h] at eq
 exact eq
private theorem bit_pack (n : Nat) (w : Nat → Word) (j : Nat) (hj : j < 64*n) :
  (packWords n w).getLsbD j = (w (j/64)).getLsbD (j%64) := by
 rw [← unpackWord_packWords n w (j := j/64) (Nat.div_lt_of_lt_mul hj), unpackWord,
  BitVec.getLsbD_extractLsb']
 simp only [show j%64 < 64 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and, Nat.div_add_mod]
theorem bit (s : MachineState) {i : Nat} (hi : i < len) (pos : Nat) :
  (read s pos len).getLsbD i =
   (word s ((pos+i)/64)).getLsbD ((pos+i)%64) := by
 have inside := covers hi pos
 rw [read, BitVec.getLsbD_extractLsb', bit_pack _ _ _ inside]
 simp only [hi, decide_true, Bool.true_and, step_index, Nat.mod_add_mod]
theorem read_eq (h : readBuffer s 80 2752 = x) (bound : pos + len ≤ 22016) :
  read s pos len = x.extractLsb' pos len := by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 rw [bit s hi, at_word h (Nat.div_lt_of_lt_mul (by omega)), BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
 simp only [hi, show (pos+i)%64 < 64 from Nat.mod_lt _ (by decide), decide_true, Bool.true_and,
  Nat.div_add_mod]
variable {kg sg vf : Image}
#print axioms window
#print axioms aligned
#print axioms at_word
#print axioms bit
#print axioms read_eq
end Alias29.U2752.PathMemory
