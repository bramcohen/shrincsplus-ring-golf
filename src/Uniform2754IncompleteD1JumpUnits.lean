import Uniform2754IncompleteD1JumpWide
import Uniform2754IncompleteD1ScaledMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit)
open _root_.Uniform2754.SideEval.Wide.Thinning (mass massFactor)
set_option Elab.async false

theorem jumpTruncated {k i : ℕ} (lt : k < i) (d b x n : ℕ) :
    jumpCoeff d k b x n i = 0 := by
  induction d generalizing k b x n with
  | zero => simp [jumpCoeff,Nat.choose_eq_zero_of_lt lt]
  | succ d ih =>
    rw [jumpCoeff]
    split
    · rfl
    rw [fastBinomialEq,sum_eq_zero,zero_mul]
    intro j hj
    rw [ih (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) lt),mul_zero]

theorem jumpAbove {table : ℕ → ℕ} (ok : jumpTest table 33 = true)
    {u q k i : ℕ} (room : jumpRoom u q k) (hk : k ≤ 28) (hi : i ≤ 28) (lt : k < i) :
    digit 576 i (jumpPaidWord table u q k) = 0 := by
  rw [jumpPaidDigit ok room hk i hi]
  apply sum_eq_zero
  intro j hj
  rw [jumpTruncated (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) lt),mul_zero]

def jumpUnits (q word i : ℕ) :=
  ceilDiv (digit 576 i word * i.factorial) (2^132 * q.factorial)

theorem jumpUnitsBound {q i : ℕ} (hi : i ≤ q) (word : ℕ) :
    digit 576 i word ≤ 2^132 * mass q (jumpUnits q word) i := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos i)
  rw [mul_left_comm i.factorial (2^132),massFactor hi,mul_comm i.factorial,←mul_assoc]
  let v := digit 576 i word * i.factorial
  let den := 2^132 * q.factorial
  have pos : 0 < den := by unfold den; positivity
  have md := Nat.mod_lt (v + den - 1) pos
  have e := Nat.mod_add_div (v + den - 1) den
  change v ≤ den * ((v + den - 1) / den)
  omega

#print axioms jumpAbove
#print axioms jumpUnitsBound
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
