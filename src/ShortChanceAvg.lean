import ShortChanceMany
import RootGameMean

/-! UNTESTED. Expectation form of `manyShort`, as `AllRows.batchFailure` does for the old bound: if every key has a
rational success probability p with 1 - p ≤ 1/2^395, then under any finite law the expected probability that at
most 2^41 requests all succeed is at least 1 - 1/2^354. The per-key short bound is a hypothesis; no fuel is
assumed. -/
namespace Short2755.Primary.RootGame
open Windows Credit Coverage RateAudit Finset
noncomputable section

/-- UNTESTED. Averaged batch bound. -/
theorem batchShort {I : Type} [Fintype I] (μ : Law I) (p : I → ℚ) (n : ℕ) (hp : ∀ i, 0 ≤ p i)
    (h : ∀ i, 1 - p i ≤ 1/2^395) (hn : n ≤ 2^41) : 1 - μ.ev (fun i => p i ^ n) ≤ 1/2^354 := by
  apply sub_le_comm.mpr
  rw [← RootGame.const μ (1 - 1/2^354)]
  apply RootGame.mono
  intro i
  exact RetryBudget.manyShort (p i) n (hp i) (h i) hn

#print axioms batchShort
end
end Short2755.Primary.RootGame
