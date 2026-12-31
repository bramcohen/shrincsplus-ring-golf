import Admission2752
import Alias29Query
namespace Alias29.U2752.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (unpackWord unpackWord_packWords)
abbrev Signature := Bytes 2752
def addr (base j : Nat) : Word := BitVec.ofNat 64 (base + 8 * j)
theorem addr_nat {base j : Nat} (bound : base + 2752 ≤ MEMORY_BYTES) (hj : j < 344) :
  (addr base j).toNat = base + 8 * j := by
 unfold addr
 rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
 unfold MEMORY_BYTES at bound
 omega
theorem access {base j : Nat} (align : base % 8 = 0)
  (bound : base + 2752 ≤ MEMORY_BYTES) (hj : j < 344) :
  accessValid (addr base j) 8 = true := by
 simp only [accessValid, rangeValid, addr_nat bound hj, Bool.and_eq_true, decide_eq_true_eq]
 omega
theorem read_iff (s : MachineState) (base n : Nat) (sig : Bytes (8*n))
  (align : base % 8 = 0) (bound : base + 8*n ≤ MEMORY_BYTES) :
  readBuffer s base (8*n) = sig ↔
   ∀ j < n, s.getMem (addr base j) = unpackWord sig j := by
 have small : base + 8 * n < 2^64 := by unfold MEMORY_BYTES at bound; omega
 have bn : (BitVec.ofNat 64 base).toNat = base := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
 have packed := readBuffer_eq_packWords s (BitVec.ofNat 64 base) n
  (by rwa [bn]) (by rwa [bn])
 rw [bn] at packed
 have chunk (j : Nat) (hj : j < n) :
   unpackWord (readBuffer s base (8*n)) j = s.getMem (addr base j) := by
  rw [packed, addr, BitVec.ofNat_add]
  have e := unpackWord_packWords n
   (fun i => s.getMem (BitVec.ofNat 64 base + BitVec.ofNat 64 (8*i))) hj
  rw [← e]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [unpackWord, BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast]
 constructor
 · rintro rfl j hj
   exact (chunk j hj).symm
 · intro h
   apply BitVec.eq_of_getLsbD_eq
   intro i hi
   have hj : i / 64 < n := by omega
   have e := congrArg (fun x : Word => x.getLsbD (i % 64))
    ((chunk _ hj).trans (h _ hj))
   simpa only [unpackWord, BitVec.getLsbD_extractLsb', Nat.mod_lt i (by decide : 0 < 64),
    decide_true, Bool.true_and, Nat.div_add_mod] using e
variable {image : Image} {sig : Signature} {ids : List Nat} {s t : MachineState} {k c : Nat}
#print axioms addr_nat
#print axioms access
#print axioms read_iff
end Alias29.U2752.Pack
