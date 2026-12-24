import Uniform2754FinalScan
import Uniform2753R1RetryScript
set_option autoImplicit false
/-! The script's retry constants (`Uniform2753R1Audit.py`, `retry`, lines 52-61) as statements about
the Lean `allowance n r = RetryBudget.R ^ n + tilt ^ r` of `Wide.Scan2754`:
* `R_pow_script`: `RetryBudget.R ^ (2 ^ 25) < 1 / 2 ^ 390` (the 25 rounded squarings);
* `allowance_script`: for `j ≤ 5`, `allowance (2 ^ 25) (26 - j) ≤ 1 / 2 ^ 272` and
  `2 ^ 41 * allowance (2 ^ 25) (26 - j) ≤ 1 / 2 ^ 231`.
The index `26 - j` is the residual `26 - |top|` with `j = |f.top| ≤ 5`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

theorem R_pow_script : RetryBudget.R ^ (2 ^ 25) < 1 / 2 ^ 390 := by
  have h := Uniform2753.R1Retry.pow_two_pow_le_tailX (scale := 2 ^ 512) (by positivity)
    (R := 1 - 1 / 120000) (by norm_num) 25
  have t := Uniform2753.R1Retry.tail_small
  unfold RetryBudget.R
  exact lt_of_le_of_lt h t

theorem allowance_script {j : ℕ} (hj : j ≤ 5) :
    allowance (2 ^ 25) (26 - j) ≤ 1 / 2 ^ 272 ∧
      2 ^ 41 * allowance (2 ^ 25) (26 - j) ≤ 1 / 2 ^ 231 := by
  have b := Uniform2753.R1Retry.once_bound R_pow_script hj
  have e : tilt = (1 : ℚ) / 8192 := rfl
  unfold allowance
  rw [e]
  exact b

#print axioms R_pow_script
#print axioms allowance_script
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
