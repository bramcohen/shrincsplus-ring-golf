import Uniform2754HighSourceCoefficient
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
open Finset
noncomputable section
set_option maxHeartbeats 2500000
abbrev Stream := ℕ → ℕ → Finset Entry
abbrev Grid := ℕ → ℕ → ℕ → ℕ → ℚ
structure Grant where
 idle : ℚ
 B : ℚ
 C : ℚ
 D : ℚ
def Grant.ok (x : Grant) := 0≤x.idle ∧ 0≤x.B ∧ 0≤x.C ∧ 0≤x.D
def packed (s : Stream) : Grid := fun h d => grid (s h d)
def term (P : Grid) (x : Grant) (h y i j l : ℕ) :=
 (x.idle * P h y i j + x.B * P (h+1) y (i+1) j + x.C * P (h+1) y i (j+1) +
   x.D * P h (y+1) i j * (y+1:ℕ)) * y.descFactorial l
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
