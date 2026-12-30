import HT3FrameRead2752
import HT3FrameAddrRoundtrip
import JoinLabelWords

/-! See docs/reduction/SignLogHT3Offsets2752.md. -/
namespace Alias29.U2752.HT3.Launch.Layout
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Frames (addr lists limit capacity modulus w)
open Uniform2752.JoinLabel (Fits divisor)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2200000

def start : Nat → Nat
  | 0 => 0xc0000
  | j+1 => start j + 72 * capacity j

theorem last : start 824 = 0x4d7210 := by decide +kernel

theorem mono : Monotone start := by
  apply monotone_nat_of_le_succ
  intro j
  rw [start]
  exact Nat.le_add_right _ _

theorem aligned (j : Nat) : start j % 8 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [start]; omega

variable {j k : Nat}

theorem apart (lt : j < k) : start j + 32 * capacity j ≤ start k := by
  have e := mono (show j+1 ≤ k from lt)
  rw [start] at e
  omega

theorem range (hi : j < 824) :
    0xc0000 ≤ start j ∧ start j + 32 * capacity j ≤ 0x4d7210 :=
  ⟨mono (Nat.zero_le j), (apart hi).trans_eq last⟩

theorem list_word (j : Nat) : lists j = w (start j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [lists,Frames.advance,Frames.stop,Frames.output,limit,ih,start]
    rw [show start j + 72 * capacity j = start j + capacity j * 32 +
      capacity j * 32 + capacity j * 4 + capacity j * 4 by omega]
    simp only [w,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl

theorem limit_word (j : Nat) : limit j (lists j) = w (start j + 32 * capacity j) := by
  rw [limit,list_word,Nat.mul_comm 32]
  simp only [w,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul] <;> rfl

theorem roundtrip {n : Nat} (h : n < 2^32) :
    ((w n).truncate 32).zeroExtend 64 = w n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
    Nat.mod_eq_of_lt h]

theorem modulus_ok (hi : j < 412) :
    Fits (modulus j) ∧ ((w (modulus j)).truncate 32).zeroExtend 64 = divisor (modulus j) := by
  have all : ∀ i : Fin 412, 0 < modulus i.val ∧ modulus i.val ≤ 2^19 ∧
      2^64 % modulus i.val < 256 := by decide +kernel
  have ok : Fits (modulus j) := all ⟨j,hi⟩
  exact ⟨ok,roundtrip (ok.2.1.trans_lt (by decide))⟩

end Alias29.U2752.HT3.Launch.Layout
