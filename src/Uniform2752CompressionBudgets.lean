import CompressionBudgetCases
import ShrincsGolf.Parameters

/-! Built in isolation before landing. Keygen half of `Submission.CompressionBudgets` with the budget as a
field, so a changed `BUDGET_KEYGEN` (or a per-candidate budget) needs no new statement.

Figures (tools/keygen_figures.py, all PASS):
* 395,263 `BUDGET_KEYGEN`: denominator of the tail rate `2^(16/B)`; not a block count of a run.
* 394,883 = 381,959 + 410 + 12,511 + 3: the moment exponent actually proved (`Cycles.fixed`,
  `Signing.keygen_le`), 380 below the budget.
* 394,471 = 381,135 + 822 + 12,511 + 3: the 2,752 scenario of `KeygenSearchBudget`, 792 below.
* 491,162 = `Cycles.tree 3 + 3`: deterministic worst-case blocks of the physical run
  (`kgPhysical`); it exceeds the budget by 95,899 and is not a moment bound. -/

namespace Uniform2752
open ShrincsGolf OracleComp OracleComp.EvalDist
set_option autoImplicit false

/-- The keygen obligation of `CompressionBudgets`, for any budget equal to `BUDGET_KEYGEN`. -/
structure KeygenBudget (submission : Submission) where
  budget : Nat
  budget_eq : budget = BUDGET_KEYGEN
  moment : ∀ secretKey : SecretKey,
    Submission.budgetMoment (submission := submission) (secretKey := secretKey)
        (program := Program.keygen) (budget := budget) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER

/-- The signing obligation, in the same form. -/
structure SignBudget (submission : Submission) where
  budget : Nat
  budget_eq : budget = BUDGET_SIGN
  moment : ∀ secretKey : SecretKey,
    Submission.budgetMoment (submission := submission) (secretKey := secretKey)
        (program := Program.sign) (budget := budget) ≤
      (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER

/-- Where the keygen budget goes: fixed prefix, search nodes, search premium, the three root
calls and a spare allowance. -/
structure KeygenAccounting (budget : Nat) where
  fixedPrefix : Nat
  nodes : Nat
  premium : Nat
  spare : Nat
  sums : fixedPrefix + nodes + premium + 3 + spare = budget

/-- The earlier row (proved) and the 2,752 scenario (not yet justified for a tree). -/
def earlierRow : KeygenAccounting BUDGET_KEYGEN :=
  ⟨381959, 410, 12511, 380, by unfold BUDGET_KEYGEN; norm_num⟩

def scenarioRow : KeygenAccounting BUDGET_KEYGEN :=
  ⟨381135, 822, 12511, 792, by unfold BUDGET_KEYGEN; norm_num⟩

theorem figures :
    381959 + 410 + 12511 + 3 = 394883 ∧ 394883 < BUDGET_KEYGEN ∧
    381135 + 822 + 12511 + 3 = 394471 ∧ BUDGET_KEYGEN < 491162 := by
  unfold BUDGET_KEYGEN
  norm_num

/-- The two halves give `CompressionBudgets`. -/
theorem compressionBudgets_of {submission : Submission}
    (keygen : KeygenBudget submission) (sign : SignBudget submission) :
    submission.CompressionBudgets := by
  refine (Submission.compressionBudgets_iff (submission := submission)).2 ⟨?_, ?_⟩
  · intro secretKey
    have h := keygen.moment secretKey
    rw [keygen.budget_eq] at h
    exact h
  · intro secretKey
    have h := sign.moment secretKey
    rw [sign.budget_eq] at h
    exact h

#print axioms figures
#print axioms compressionBudgets_of
end Uniform2752
