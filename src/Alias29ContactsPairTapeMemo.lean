import Alias29ContactsPairTapeCanon
import Alias29ContactsPairTapeProof
namespace Alias29.PairLite.Tape
open FastRows
theorem canonEq {α : Type} (n : ℕ) (f : ℕ → α) : canon n f = f n := by cases n <;> rfl
theorem memoEq (B : Rates) : memo B = B := by
  funext w f k x y z
  cases w <;> simp [memo,canonEq]
theorem smallEq (A : Cells) (u q D n : ℕ) : small A u q D n = roll A u q D n := by
  induction n with
  | zero => exact memoEq _
  | succ n ih => rw [small,roll,memoEq,ih]
theorem smallTotalEq (A : Cells) (u q D : ℕ) (seen : Bool) :
    smallTotal A u q D seen = result A u q D seen := by
  rw [smallTotal,smallEq];rfl
#print axioms smallTotalEq
end Alias29.PairLite.Tape
