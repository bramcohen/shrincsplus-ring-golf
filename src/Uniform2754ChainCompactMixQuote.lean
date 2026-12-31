import Uniform2754SmallQuote
namespace Uniform2754.ChainCompact.Mix
open Finset Uniform2754.Small Short2755.Primary.RootGame.Alias29.Reentry
open ChainBins.Group
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
def spike (p1 p2 p5 p6 : ℕ) :=
 max (max (8*p1-(p5+p6)) (8*p2-p6)) (max (4*p5+2*p6) (4*p6))
def unitPrice (D : ℕ) (P : ℕ → ℕ → ℕ) (l t : ℕ) : ℚ := P l t / (D:ℚ)
def single (D : ℕ) (P : ℕ → ℕ → ℕ) (W : ℕ) := (W:ℚ)/D - 2*unitPrice D P 0 1
end Uniform2754.ChainCompact.Mix
