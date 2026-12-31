import PrefixMean
import RootCountSingle
import RootEarlyBind
import RootFitsModel
import RootFitsLayout
import SeventeenCap
import RootEarlyFM
namespace Short2755.Primary.RootGame.PrefixMean
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 10000
variable {I : Type} [Fintype I] {μ : Law I} {q : ℕ}
theorem eight (a : FactorialCount μ q) (h : q ≤ 2^48) :
  μ.ev (fun i => ((a.n i).choose 8 : ℚ)) ≤ 1/2^344 := by
 apply (a.moments 8).trans
 have u : (q.choose 8:ℚ) ≤ (q:ℚ)^8 / (Nat.factorial 8:ℕ) := Nat.choose_le_pow_div 8 q
 have t : (q:ℚ) ≤ 2^48 := by exact_mod_cast h
 apply (mul_le_mul_of_nonneg_right (u.trans (div_le_div_of_nonneg_right
  (pow_le_pow_left₀ (by positivity) t 8) (by positivity))) (by positivity : 0 ≤ s^8)).trans
 decide +kernel
def firstFee : ℚ := (1/40000)/2^127
end
end Short2755.Primary.RootGame.PrefixMean
