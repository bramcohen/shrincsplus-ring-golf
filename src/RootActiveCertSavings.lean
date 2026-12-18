import RootActiveCertDiscount
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootPrice
open Shared
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
theorem limits : penaltyMax 7 * (285/1000) ≤ 341/10^7 ∧
    penaltyMax 8 * (285/1000) ≤ 1204/10^9 ∧
    penaltyMax 9 * (285/1000) ≤ 425/10^10 ∧
    penaltyMax 10 * (285/1000) ≤ 15/10^10 ∧
    penaltyMax 11 * (285/1000) ≤ 53/10^12 ∧
    penaltyMax 12 * (285/1000) ≤ 187/10^14 := by decide +kernel

theorem savings (h : three id ≤ 285/1000) :
    three price - restThree 7 price ≤ 341/10^7 ∧
    three price - restThree 8 price ≤ 1204/10^9 ∧
    three price - restThree 9 price ≤ 425/10^10 ∧
    three price - restThree 10 price ≤ 15/10^10 ∧
    three price - restThree 11 price ≤ 53/10^12 ∧
    three price - restThree 12 price ≤ 187/10^14 := by
  have step (k : ℕ) : three price - restThree k price ≤ penaltyMax k * (285/1000) := by
    have hd := (repricing .equal).1
    have hs := scale_pos
    exact (priced k).trans (mul_le_mul_of_nonneg_left h (by unfold penaltyMax ratioMax; positivity))
  exact ⟨(step 7).trans limits.1, (step 8).trans limits.2.1, (step 9).trans limits.2.2.1,
    (step 10).trans limits.2.2.2.1, (step 11).trans limits.2.2.2.2.1,
    (step 12).trans limits.2.2.2.2.2⟩
#print axioms savings
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
