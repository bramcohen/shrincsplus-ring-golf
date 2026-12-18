import Alias29RingBytes
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

open Fields (serialize Mem)
theorem lowSerialized (m n : Mem) (u : Alphabet.Symbols) (j : Nat) (l : j < 5) :
    SameLow (serialize m u (BitVec.ofNat 64 (5120+8*j))) (serialize n u (BitVec.ofNat 64 (5120+8*j))) 64 := by
  interval_cases j <;> exact (mergeLow _ _ _ _).1
theorem lastSerialized (m n : Mem) (u : Alphabet.Symbols) :
    SameLow (serialize m u 5160#64) (serialize n u 5160#64) 56 := (mergeLow _ _ _ _).2

theorem lowRead (m n : Mem) (u : Alphabet.Symbols) (j : Nat) (l : j < 46) :
    extractByte (serialize m u (alignToDword (digitAt j))) (byteOffset (digitAt j)) =
    extractByte (serialize n u (alignToDword (digitAt j))) (byteOffset (digitAt j)) := by
  have e : alignToDword (digitAt j) = BitVec.ofNat 64 (5120+8*(j/8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat,digitAt,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 5120+j < 2^64 by omega),Nat.mod_eq_of_lt (show 5120+8*(j/8) < 2^64 by omega)]
    omega
  have b : byteOffset (digitAt j) = j%8 := by
    rw [byteOffset_eq,digitAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 5120+j < 2^64 by omega)]
    omega
  rw [e,b]
  by_cases h : j < 40
  · exact (lowSerialized m n u _ (by omega)).byte _ (by omega)
  · rw [show j/8=5 by omega]
    exact (lastSerialized m n u).byte _ (by omega)

theorem SameLow.half {x y n} (h : SameLow x y n) (j : Nat) (hj : j*16+16 ≤ n) :
    extractHalfword x j = extractHalfword y j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold extractHalfword
  simp only [BitVec.truncate_eq_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,hi,decide_true,Bool.true_and]
  exact h _ (by omega)
#print axioms lowRead
#print axioms SameLow.half
end Alias29.Images.Ring
