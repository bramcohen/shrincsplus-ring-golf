import VerifierForwardRead
import Uniform2754CallsTrace
import VerifierRing2752

/-! The verifier's 46 stored caps and the 47 serialized digits.
The guard has one cap in its record and a separate digit at 5166. -/
namespace Alias29.U2752.Verifier.Forward
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

/-- Row 45 stores 13. Its full chain has 13 + 22 = 35 steps. -/
def rowCap (i : Nat) := if i = 45 then 13 else Uniform2754.Calls.cap i

def Caps (s : MachineState) : Prop :=
  ∀ i, i < 46 → (s.getByte (capAt i)).toNat = rowCap i

variable {s t : MachineState}

private theorem bytes : ∀ i : Fin 46,
    ((((Images.ro.drop 712).take 46)[i.val]?).getD 0).toNat = rowCap i.val := by
  decide +kernel

theorem Caps.of_data (h : Images.At s base data) : Caps s := by
  have r : Images.At s base routines := h.left.left.left.left.left
  have table := r.left.left.left.left.right
  simp only [base, Images.alphabet, List.length_append, Images.unpack_len] at table
  intro i hi
  have len : i < ((Images.ro.drop 712).take 46).length := by
    simp only [List.length_take, List.length_drop, Images.ro, Images.unpack_len]
    omega
  have b : ((((Images.ro.drop 712).take 46)[i]?).getD 0).toNat = rowCap i := bytes ⟨i, hi⟩
  rw [List.getElem?_eq_getElem len, Option.getD_some] at b
  exact (congrArg BitVec.toNat (table _ len)).trans b

theorem Caps.initial (kg sg : Image) (input : ShrincsGolf.Input size .verify) :
    Caps (initialState (submission kg sg image) .verify input) := by
  have src : Images.At (initialState (submission kg sg image) .verify input)
      (dataBase image) data :=
    (U2752.loaded (kg := kg) (sg := sg) (vf := image) .verify input valid.1).data
  rw [facts.2] at src
  exact of_data src

/-- The first and last data bytes are on partial doublewords. -/
theorem Caps.keep (c : Caps s) (frame : ∀ w : Word, 0xfe8110 ≤ w.toNat →
    w.toNat < 0xfe8148 → w.toNat % 8 = 0 → t.getMem w = s.getMem w) : Caps t := by
  intro i hi
  rw [← c i hi, MachineState.getByte, MachineState.getByte, frame] <;>
    rw [alignToDword_toNat, capAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 0xfe8116+i < 2^64 by omega)] <;> omega

open RingDigits (digit symbol)

private def groupCap (j : Nat) := if j = 0 then 7 else if j = 1 then 6 else if j < 8 then 8 else 7
private def groupSum (j : Nat) := if j = 0 then 8 else if j = 1 then 9 else 12

private theorem validGroup (u : Alphabet.Symbols) (j : Nat) (hj : j < 11) :
    Alphabet.valid (groupCap j) (groupSum j) (symbol u j) := by
  interval_cases j
  · exact Alphabet.topOK _ u.1.isLt
  · exact Alphabet.secondOK _ u.2.1.isLt
  · exact Alphabet.middleOK _ u.2.2.1.isLt
  · exact Alphabet.middleOK _ u.2.2.2.1.isLt
  · exact Alphabet.middleOK _ u.2.2.2.2.1.isLt
  · exact Alphabet.middleOK _ u.2.2.2.2.2.1.isLt
  · exact Alphabet.middleOK _ u.2.2.2.2.2.2.1.isLt
  · exact Alphabet.middleOK _ u.2.2.2.2.2.2.2.1.isLt
  · exact Alphabet.lastOK _ u.2.2.2.2.2.2.2.2.1.isLt
  · exact Alphabet.lastOK _ u.2.2.2.2.2.2.2.2.2.1.isLt
  · exact Alphabet.lastOK _ u.2.2.2.2.2.2.2.2.2.2.1.isLt

theorem guard_digits (u : Alphabet.Symbols) :
    digit u 44 ≤ 11 ∧ digit u 45 ≤ 13 ∧ digit u 46 ≤ 22 ∧
      digit u 44 + digit u 45 + digit u 46 = 22 :=
  Alphabet.guardOK _ u.2.2.2.2.2.2.2.2.2.2.2.isLt

theorem digit_le (u : Alphabet.Symbols) (i : Nat) (h : i < 46) : digit u i ≤ rowCap i := by
  by_cases hi : i < 44
  · have g := validGroup u (i/4) (by omega)
    have cap : rowCap i = groupCap (i/4) := by
      unfold rowCap Uniform2754.Calls.cap groupCap
      split_ifs <;> omega
    rw [digit, if_neg (by omega), cap]
    rcases show i%4 = 0 ∨ i%4 = 1 ∨ i%4 = 2 ∨ i%4 = 3 by omega with a|a|a|a <;> rw [a]
    · exact g.1
    · exact g.2.1
    · exact g.2.2.1
    · exact g.2.2.2.1
  · rcases show i = 44 ∨ i = 45 by omega with rfl|rfl
    · exact (guard_digits u).1
    · exact (guard_digits u).2.1

end Alias29.U2752.Verifier.Forward
