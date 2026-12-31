import Uniform2754ChainRimDuplex
import Mathlib.Algebra.Polynomial.BigOperators
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Assignment Signed Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000
def maskedCost (q N : ℕ) (K : ℕ → ℕ → ℚ) (p : ℚ[X]) :=
 ∑ a ∈ range (N+1), ∑ b ∈ range (q+1),p.coeff ((q+1)*a+b)*K a b
