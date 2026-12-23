import Uniform2754IncompleteD1ClassLanes

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide (digit shiftDigit digitNext)
set_option Elab.async false

theorem digitOneBit {w : ℕ} (ok : 1 < 2^w) (h i : ℕ) :
    digit w i (1 <<< (h*w)) = if i = h then 1 else 0 := by
  rw [shiftDigit]
  rcases lt_trichotomy i h with lt|eq|gt
  · rw [if_neg lt.not_ge,if_neg lt.ne]
  · subst i
    rw [if_pos le_rfl,if_pos rfl,Nat.sub_self,digit,Nat.zero_mul,pow_zero,
      Nat.div_one,Nat.mod_eq_of_lt ok]
  rw [if_pos gt.le,if_neg gt.ne',show i-h = (i-h-1)+1 by omega,digitNext,
    Nat.div_eq_of_lt ok]
  simp

theorem lanesUnit (w h : ℕ) (small : h < 4) :
    ClassLanes w (1 <<< (h*w)) 1
      (fun z a => if a = 0 ∧ min z.1 h = z.2 then 1 else 0) := by
  intro ok
  constructor
  · intro i
    rw [digitOneBit ok]
    split <;> decide
  intro z a
  dsimp only [classLane]
  rw [sum_eq_single_of_mem h (mem_range.mpr small)]
  · rw [digitOneBit ok]
    split_ifs <;> omega
  intro i hi ne
  have lt := mem_range.mp hi
  rw [digitOneBit ok,if_neg (by omega : 4*a+i ≠ h)]
  simp

#print axioms lanesUnit
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
