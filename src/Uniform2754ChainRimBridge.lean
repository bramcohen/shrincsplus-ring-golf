import Uniform2754OrdinaryHistoryProbeOwnerFlat
import Uniform2754RimArithmeticEndExact78
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Pool Signed Reentry.Uniform2754.HighSource.Rolling RimArithmetic
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
def read : List ℤ → ℕ → ℤ
 | [], _ => 0
 | x::_, 0 => x
 | _::xs, i+1 => read xs i
def delta : List ℤ → List ℤ
 | [] => []
 | x::xs => (read xs 0 - 256*x) :: delta xs
def power : ℕ → List ℤ → List ℤ
 | 0,x => x
 | n+1,x => delta (power n x)
def nums (c i : ℕ) :=
 (read (power i ((lookup candidate78 c).map Int.ofNat)) 0).toNat
noncomputable def price (c i : ℕ) : ℚ :=
 if 6 ≤ c then pulse0 i else (nums c i : ℚ) / denominator 0
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
