import Uniform2754IncompleteD1ShiftDot

namespace Uniform2754.D1.Fresh
open Finset
open Uniform2754.SideEval.Wide (digit)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

/-- Read a price only when at least one column of its input row is nonzero. -/
def sparseShift (w t n x : ℕ) (p : ℕ → ℕ) :=
  foldNat (fun i =>
    let y := (x >>> (i*t*w)) % (1 <<< (t*w))
    if y = 0 then 0 else p i * y) n

theorem sparseShiftEq (w t n x : ℕ) (p : ℕ → ℕ) :
    sparseShift w t n x p = shiftDot w t n x p := by
  rw [sparseShift,shiftDot,foldNatSum,foldNatSum]
  apply sum_congr rfl
  intro i _
  dsimp only
  split
  next h => rw [h,mul_zero]
  rfl

#print axioms sparseShiftEq
end Uniform2754.D1.Fresh
