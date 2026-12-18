import Alias29RingCaps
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

def AtBit (x y : Word) (i : Nat) := x.getLsbD i = y.getLsbD i
def SameLow (x y : Word) (n : Nat) := ∀ i, i < n → AtBit x y i

theorem byteClear {x y : Word} {i : Nat} (hi : i < 64) (j : Nat) (b : BitVec 8)
    (f : i < j*8 ∨ j*8+8 ≤ i → AtBit x y i) :
    AtBit (replaceByte x j b) (replaceByte y j b) i := by
  unfold AtBit replaceByte at *
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not]
  by_cases e : i < j*8 ∨ j*8+8 ≤ i
  · rw [f e]
  · have v : i - j*8 < 8 := by omega
    have r : (0xff#64).getLsbD (i-j*8) = true := by generalize i-j*8 = k at *;interval_cases k <;> decide
    have m : ¬i < j*8 := by omega
    simp only [BitVec.getLsbD_shiftLeft,m,r,hi];simp
theorem halfClear {x y : Word} {i : Nat} (hi : i < 64) (j : Nat) (b : BitVec 16)
    (f : i < j*16 ∨ j*16+16 ≤ i → AtBit x y i) :
    AtBit (replaceHalfword x j b) (replaceHalfword y j b) i := by
  unfold AtBit replaceHalfword at *
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not]
  by_cases e : i < j*16 ∨ j*16+16 ≤ i
  · rw [f e]
  · have v : i - j*16 < 16 := by omega
    have r : (0xffff#64).getLsbD (i-j*16) = true := by generalize i-j*16 = k at *;interval_cases k <;> decide
    have m : ¬i < j*16 := by omega
    simp only [BitVec.getLsbD_shiftLeft,m,r,hi];simp

theorem packedLow (a b x y z : Word) (c d : BitVec 8) :
    SameLow (packed a x y z c d) (packed b x y z c d) 56 := by
  intro i l
  have h : i < 64 := by omega
  unfold packed mix
  iterate 3 (apply byteClear h;intro)
  iterate 2 (apply halfClear h;intro)
  exfalso;omega

theorem mergeLow (a b x y : Word) :
    SameLow (Fields.merge4 (Fields.merge4 a x 0 false) y 4 false)
      (Fields.merge4 (Fields.merge4 b x 0 false) y 4 false) 64 ∧
    SameLow (Fields.merge4 (Fields.merge4 a y 4 true) x 0 false)
      (Fields.merge4 (Fields.merge4 b y 4 true) x 0 false) 56 := by
  constructor <;> intro i l <;> have h : i < 64 := by omega
  all_goals
    simp only [Fields.merge4,Bool.false_eq_true,if_false,if_true]
    repeat' first | apply byteClear h | intro
    exfalso;omega

theorem SameLow.byte {x y n} (h : SameLow x y n) (j : Nat) (hj : j*8+8 ≤ n) :
    extractByte x j = extractByte y j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [extractByte_getLsbD,extractByte_getLsbD]
  exact congrArg (decide (i<8) && ·) (h (j*8+i) (by omega))
#print axioms packedLow
#print axioms mergeLow
end Alias29.Images.Ring
