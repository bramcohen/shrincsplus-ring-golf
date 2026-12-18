import RootPrefixKernel
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 200000000
set_option maxRecDepth 30000
def keyM (a : Word) : ℕ := 10*digit 2 a 0 + digit 2 a 1
def mult (a : Word) : ℕ := ∑ b : Word, if keyM a = keyM b then 1 else 0
theorem rates : (∑ a, mult a) = 1445 ∧ (∑ a, (mult a)^2) = 8571 := by decide +kernel
theorem digitsM : ∀ a : Word, digit 2 a 0 + digit 2 a 1 + digit 2 a 2 = 9 ∧ digit 2 a 1 ≤ 8 :=
  by decide +kernel
#print axioms rates
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
