import Uniform2754IncompleteD1JumpWord
import Uniform2754IncompleteD1LaneSum

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit digitNext shiftDigit weightedLaneSum)
set_option Elab.async false

theorem jumpUnit (w : ℕ) (pos : 0 < w) (i j : ℕ) :
    digit w i ((2^w)^j) = if i = j then 1 else 0 := by
  have room : 1 < (2:ℕ)^w := Nat.one_lt_pow pos.ne' (by decide)
  have e : (2^w)^j = (1:ℕ) <<< (j*w) := by
    rw [Nat.shiftLeft_eq,one_mul,←pow_mul,Nat.mul_comm w]
  have base (k : ℕ) : digit w k 1 = if k = 0 then 1 else 0 := by
    cases k with
    | zero => simp [digit,Nat.mod_eq_of_lt room]
    | succ k => rw [digitNext,Nat.div_eq_of_lt room]; simp
  rw [e,shiftDigit,base]
  split_ifs <;> omega

theorem jumpDigit {w d k b x n : ℕ} (pos : 0 < w) (hk : k ≤ 28)
    (room : jumpWord 1 d k b x n < 2^w) (i : ℕ) (hi : i ≤ 28) :
    digit w i (jumpWord (2^w) d k b x n) = jumpCoeff d k b x n i := by
  rw [jumpWordEq _ _ _ _ _ _ hk] at room ⊢
  simp only [one_pow,mul_one] at room
  rw [weightedLaneSum]
  · simp [jumpUnit w pos,mem_range,show i < 29 by omega]
  intro a
  refine lt_of_le_of_lt (sum_le_sum ?_) room
  intro j _
  rw [jumpUnit w pos]
  split <;> simp

#print axioms jumpDigit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
