import Uniform2754IncompleteD1JumpDigits
import Uniform2754IncompleteD1QuietCache

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
set_option Elab.async false

def jumpEntry (z value : ℕ) :=
  let k := z%29
  let b := z/29
  Nat.ble (jumpWord 1 2 k b 0 0) (2^192-1) &&
    Nat.beq value (jumpWord (2^192) 2 k b 0 0)

def jumpTest (table : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | z+1 => jumpTest table z && jumpEntry z (table z)

theorem jumpMore {table : ℕ → ℕ} {z : ℕ} (prev : jumpTest table z = true)
    (entry : jumpEntry z (table z) = true) : jumpTest table (z+1) = true := by
  rw [jumpTest,prev,entry]; rfl

theorem jumpChecked {table : ℕ → ℕ} {n : ℕ} (h : jumpTest table n = true)
    (z : ℕ) (hz : z < n) : jumpEntry z (table z) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [jumpTest,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hz) with rfl | lt
    · exact h.2
    exact ih h.1 lt

theorem jumpLookup {table : ℕ → ℕ} (h : jumpTest table 33 = true)
    (k j i : ℕ) (hj : j ≤ 28) (hi : i ≤ 28) :
    digit 192 i (table (quietIndex k j)) = jumpCoeff 2 j (quietBit 0 k 0 j) 0 0 i := by
  have hidx : quietIndex k j < 33 := by unfold quietIndex; split <;> omega
  have a : quietIndex k j % 29 = j := by unfold quietIndex; split <;> omega
  have b : quietIndex k j / 29 = quietBit 0 k 0 j := by
    unfold quietIndex quietBit
    split
    · rw [show (j+29)/29 = 1 by omega]; rfl
    exact Nat.div_eq_of_lt (by omega)
  have ok := jumpChecked h _ hidx
  simp only [jumpEntry,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,a,b] at ok
  rw [ok.2]
  exact jumpDigit (by decide) hj (by have := ok.1; omega) i hi

#print axioms jumpLookup
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
