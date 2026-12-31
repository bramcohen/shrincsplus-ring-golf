import Uniform2754HighSourceRolling
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
noncomputable section
set_option maxHeartbeats 2600000
def phi (c d l : ℕ) :=
 ∑ r ∈ range (c+1),∑ s ∈ range (d+1),if r+s=l then
   (c.choose r:ℚ) * d.choose s * (1/3:ℚ)^s else 0
def reuse (b c d j l : ℕ) := ((j+l).factorial:ℚ) * b.choose j * phi c d l
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
