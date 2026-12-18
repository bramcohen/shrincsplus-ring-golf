import Uniform2754RimArithmeticGuard
import Uniform2754RimArithmeticDefSlot
import Uniform2754RimArithmeticDefRank

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

/-- Exact contraction for one signed row. Choose f of h primary aliases
for the rank kernel, then j of the others to reach the next table.
A row blocking d sites contributes (A-d)^(h-f-j), with signed subtraction. -/
def contract (A : ℕ) (T : Moments) (p : Pattern) (v : Cut) (d c h : ℕ) : ℤ :=
  ((List.range (h+1)).map fun f =>
    (h.choose f : ℤ) *
      ((List.range (c+f+1)).map fun i =>
        (kernel p c f i : ℤ) *
          ((List.range (h-f+1)).map fun j =>
            ((h-f).choose j : ℤ) * ((A : ℤ)-d)^(h-f-j) * T v i j).sum).sum).sum

def block (heights : List ℕ) (A : ℕ) (T : Moments) : Moments :=
  fun u c h => runSlots heights u fun p v d => contract A T p v d c h

def later : Moments := block [5,4,3,2] 56 guards
def earlier : Moments := block [9,8,7,6] (256-77) later

def numerator (c h : ℕ) : ℤ := earlier (0,0) c h
def denominator (h : ℕ) : ℕ := (1020 * 32400^2)^79 * 256^h

def transfer (c h : ℕ) : ℚ := (numerator c h : ℚ) / denominator h

theorem denominator_pos (h : ℕ) : 0 < denominator h := by
  exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
