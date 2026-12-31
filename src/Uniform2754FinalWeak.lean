import Uniform2754FinalCases
namespace Short2755.Primary.RootGame.Alias29.External.Final2754
open Windows RateAudit Finset Census Batch
open CellChoice.Build
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Short2755.Primary.RootGame.Alias29.External.Wide
def earlyCharge (a : SetData) (q : ℕ) (w : Row) :=
 if q ≤ 2^48 then 16 * mean a (min q (2^40)+8) + 1/2^344
 else 1/2^367 + 2*(w.cap:ℚ)*mean a (min q (2^40)+w.cap)
theorem retry_limit {q : ℕ} (low : 1 ≤ q) {x : ℚ} (once : 1-x ≤ 1/2^272)
  {n : ℕ} (hn : n ≤ 2^41) : 1-x^n ≤ allowanceAt q/1000 := by
 have b := one_add_mul_le_pow (show -2 ≤ x-1 by linarith only [once]) n
 rw [show 1+(x-1) = x by ring] at b
 have z : (n : ℚ) ≤ 2^41 := by exact_mod_cast hn
 have c := mul_le_mul_of_nonneg_left once (Nat.cast_nonneg (α:=ℚ) n)
 have l : (1:ℚ) ≤ q := by exact_mod_cast low
 linarith only [z,c,b,l,floor_allowance q]
#print axioms retry_limit
end
end Short2755.Primary.RootGame.Alias29.External.Final2754
