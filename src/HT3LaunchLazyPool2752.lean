import HT3LaunchLazyExecute2752

/-! Prove the physical list placement once for the whole installed
heap. Each frame reserves two record arrays and two index arrays. -/
namespace Alias29.U2752.HT3.Launch.Group.Lazy
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Frames (capacity lists)

def base : Nat → Nat
  | 0 => 0xc0000
  | j+1 => base j + 72 * capacity j

private theorem shifted (x n : Nat) :
    Frames.w x <<< n = Frames.w (x * 2^n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_mul_mod,
    BitVec.toNat_ofNat]

theorem base_word (j : Nat) : lists j = Frames.w (base j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [lists,Frames.advance,Frames.stop,Frames.output,Frames.limit,ih,shifted,shifted]
    simp only [Frames.w,← BitVec.ofNat_add]
    congr 1
    rw [base]
    omega

theorem base_mono : Monotone base := by
  apply monotone_nat_of_le_succ
  intro j
  rw [base]
  omega

theorem base_aligned (j : Nat) : base j % 8 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [base]; omega

theorem base_end : base 824 ≤ 0x830000 := by decide +kernel

theorem pool {j : Nat} (hi : j < 824) :
    0xb2010 ≤ base j ∧ base j + 32*capacity j ≤ 0x830000 := by
  have low : base 0 ≤ base j := base_mono (Nat.zero_le _)
  have high := (base_mono (show j+1 ≤ 824 from hi)).trans base_end
  rw [base] at high
  change 0xc0000 ≤ base j at low
  omega

theorem separate {i j : Nat} (lt : i < j) : base i + 32*capacity i ≤ base j := by
  have eq := base_mono (show i+1 ≤ j from lt)
  rw [base] at eq
  omega

private theorem trunc {n : Nat} (lt : n < 2^32) :
    ((Frames.w n).truncate 32).zeroExtend 64 = Frames.w n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
    Nat.mod_eq_of_lt lt]

theorem list_start {j : Nat} (hi : j < 824) :
    ((lists j).truncate 32).zeroExtend 64 = Frames.w (base j) := by
  rw [base_word]
  exact trunc (by have := (pool hi).2; omega)

theorem list_limit {j : Nat} (hi : j < 824) :
    (((Frames.limit j (lists j)).truncate 32).zeroExtend 64).toNat = base j + 32*capacity j := by
  have bound := (pool hi).2
  rw [Frames.limit,base_word,shifted,← BitVec.ofNat_add,trunc (by omega),BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem node_modulus {j : Nat} (hi : j < 412) : Fits (Frames.modulus j) ∧
    ((Frames.w (Frames.modulus j)).truncate 32).zeroExtend 64 = divisor (Frames.modulus j) := by
  have all : ∀ i : Fin 412, Fits (Frames.modulus i.val) := by
    unfold Fits
    decide +kernel
  have fit := all ⟨j,hi⟩
  exact ⟨fit,trunc (by have : Frames.modulus j ≤ 2^19 := fit.2.1; omega)⟩

#print axioms base_word
#print axioms base_mono
#print axioms base_aligned
#print axioms base_end
#print axioms pool
#print axioms separate
#print axioms list_start
#print axioms list_limit
#print axioms node_modulus
end Alias29.U2752.HT3.Launch.Group.Lazy
