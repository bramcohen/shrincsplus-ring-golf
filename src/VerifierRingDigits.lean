import VerifierRingLayout

/-! Read the 47 bytes of the ring buffer individually. The last symbol
is stored before its neighbour. Its third digit occupies five bits. -/
namespace Alias29.U2752.Verifier.RingDigits
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Fields
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1600000

/-- Halfword by output group, including the three-digit guard at 11. -/
def symbol (u : Alphabet.Symbols) : ℕ → ℕ
  | 0 => Alphabet.word Alphabet.top u.1.val
  | 1 => Alphabet.word Alphabet.second u.2.1.val
  | 2 => Alphabet.word Alphabet.middle u.2.2.1.val
  | 3 => Alphabet.word Alphabet.middle u.2.2.2.1.val
  | 4 => Alphabet.word Alphabet.middle u.2.2.2.2.1.val
  | 5 => Alphabet.word Alphabet.middle u.2.2.2.2.2.1.val
  | 6 => Alphabet.word Alphabet.middle u.2.2.2.2.2.2.1.val
  | 7 => Alphabet.word Alphabet.middle u.2.2.2.2.2.2.2.1.val
  | 8 => Alphabet.word Alphabet.last u.2.2.2.2.2.2.2.2.1.val
  | 9 => Alphabet.word Alphabet.last u.2.2.2.2.2.2.2.2.2.1.val
  | 10 => Alphabet.word Alphabet.last u.2.2.2.2.2.2.2.2.2.2.1.val
  | _ => Alphabet.word Alphabet.guard u.2.2.2.2.2.2.2.2.2.2.2.val

def digit (u : Alphabet.Symbols) (j : ℕ) : ℕ :=
  if j = 46 then symbol u 11 / 256 else Alphabet.digit (symbol u (j/4)) (j%4)

private theorem replace (w : Word) (v : Byte) (k j : ℕ) (hj : j < 8) :
    extractByte (replaceByte w k v) j = if j = k then v else extractByte w j := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have inside : j*8 + i < 64 := by omega
  rw [extractByte_getLsbD]
  simp only [replaceByte, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, inside,
    decide_true, Bool.true_and]
  split
  · subst k
    have mask : (255#64).getLsbD i = true := by interval_cases i <;> decide
    simp [mask, show i < 64 by omega]
  · rename_i h
    rw [extractByte_getLsbD]
    by_cases lt : j*8 + i < k*8
    · simp [lt, hi]
    · have l : 8 ≤ j*8 + i - k*8 := by omega
      have mask : (255#64).getLsbD (j*8 + i - k*8) = false := by
        rw [show 255#64 = (255#8).setWidth 64 from rfl, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_of_ge _ _ l, Bool.and_false]
      simp [mask, hi, lt, BitVec.getLsbD_of_ge v _ l]

private def group (n : ℕ) := (BitVec.ofNat 16 n).zeroExtend 64

private def pairWord (old : Word) (x y : ℕ) (last : Bool) :=
  if last then merge4 (merge4 old (group y) 4 true) (group x) 0 false
  else merge4 (merge4 old (group x) 0 false) (group y) 4 false

private theorem nibble (x : Word) : (nib x).toNat = x.toNat % 16 := by
  rw [nib, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_and,
    show (15#64).toNat = 2^4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem guardBits (x : ℕ) : x &&& 31 = x % 32 :=
  Nat.and_two_pow_sub_one_eq_mod _ 5

private theorem readPair (old : Word) (x y j : ℕ) (last : Bool)
    (hj : j < if last then 7 else 8) :
    (extractByte (pairWord old x y last) j).toNat =
      if last ∧ j = 6 then y/256%32 else Alphabet.digit (if j < 4 then x else y) (j%4) := by
  cases last <;> simp at hj <;> interval_cases j <;>
    simp (disch := decide) [pairWord, merge4, replace, nibble, guardBits, group,
      BitVec.zeroExtend, BitVec.toNat_setWidth, Alphabet.digit, Nat.shiftRight_eq_div_pow] <;>
    omega

/-- Each of the first 46 bytes is a nibble. The guard's final value is
the full quotient by 256, since the table bounds it by 22. -/
theorem readDigit {s : MachineState} {m : Mem} {u : Alphabet.Symbols}
    (h : s.mem = serialize m u) (j : ℕ) (hj : j < 47) :
    (s.getByte (BitVec.ofNat 64 (5120+j))).toNat = digit u j := by
  have packs (k : ℕ) (hk : k < 6) :
      s.getMem (BitVec.ofNat 64 (5120+8*k)) =
        pairWord (m (BitVec.ofNat 64 (5120+8*k))) (symbol u (2*k))
          (symbol u (2*k+1)) (decide (k=5)) := by
    rw [MachineState.getMem, h]
    interval_cases k <;> rfl
  have address : alignToDword (BitVec.ofNat 64 (5120+j)) = BitVec.ofNat 64 (5120+8*(j/8)) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 5120+j < 2^64 by omega),
      Nat.mod_eq_of_lt (show 5120+8*(j/8) < 2^64 by omega)]
    omega
  have off : byteOffset (BitVec.ofNat 64 (5120+j)) = j%8 := by
    rw [byteOffset_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 5120+j < 2^64 by omega)]
    omega
  unfold MachineState.getByte
  rw [address, off, packs _ (by omega), readPair _ _ _ _ _ (by simp; split <;> omega)]
  have pos : (if j%8 < 4 then symbol u (2*(j/8)) else symbol u (2*(j/8)+1)) =
      symbol u (j/4) := by split <;> congr 1 <;> omega
  simp only [pos, show j%8%4 = j%4 by omega, digit, decide_eq_true_eq]
  by_cases last : j = 46
  · have small : symbol u 11 / 256 ≤ 22 :=
      (Alphabet.guardOK _ u.2.2.2.2.2.2.2.2.2.2.2.isLt).2.2.1
    subst j
    rw [if_pos (by decide), if_pos rfl]
    exact Nat.mod_eq_of_lt (by change symbol u 11 / 256 < 32; omega)
  · rw [if_neg (by omega), if_neg last]

end Alias29.U2752.Verifier.RingDigits
