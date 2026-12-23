import ShrincsGolf.Statements

/-! UNTESTED. `Submission.CompressionBudgets` is exactly two obligations, one for keygen with
`BUDGET_KEYGEN` and one for signing with `BUDGET_SIGN`; verification has no budget. -/

namespace ShrincsGolf
open OracleComp OracleComp.EvalDist

/-- The compression-budget moment of one program for one secret key, as `CompressionBudgets`
states it. -/
noncomputable def Submission.budgetMoment (submission : Submission) (secretKey : SecretKey)
    (program : Program) (budget : Nat) : ENNReal :=
  expectedValue (do let message ← ($ᵗ Message : ProbComp Message)
                    withRandomOracle (submission.honest secretKey message))
    (fun result => (2 : ENNReal) ^
      ((COMPRESSION_TAIL_PARAMETER : ℝ) * (result.compressions program : ℝ) / budget))

theorem Submission.compressionBudgets_iff (submission : Submission) :
    submission.CompressionBudgets ↔
      (∀ secretKey, submission.budgetMoment secretKey .keygen BUDGET_KEYGEN ≤
          (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER) ∧
      (∀ secretKey, submission.budgetMoment secretKey .sign BUDGET_SIGN ≤
          (2 : ENNReal) ^ COMPRESSION_TAIL_PARAMETER) := by
  constructor
  · intro h
    exact ⟨fun secretKey => h secretKey .keygen BUDGET_KEYGEN rfl,
      fun secretKey => h secretKey .sign BUDGET_SIGN rfl⟩
  · rintro ⟨hk, hs⟩ secretKey program budget hb
    cases program
    · simp only [Program.budget, Option.some.injEq] at hb
      subst hb
      exact hk secretKey
    · simp only [Program.budget, Option.some.injEq] at hb
      subst hb
      exact hs secretKey
    · simp [Program.budget] at hb

#print axioms Submission.compressionBudgets_iff
end ShrincsGolf
