import RootJoint
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Measure Finset RootBudget RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
variable (U : ℕ) {q : ℕ} (v : Fin q → Front) (x y : Fin q → Guard)
def blank : Front := (0,fun _ => 0,fun _ => 0)
def test (g h : Guard) (d : ℕ) :=
 meets 14 d (attach blank g) (attach blank h) ∨ d = 2 ∧ leafSent (attach blank g) (attach blank h)
variable (i : Fin 31) (b : Fin (load i) → Front) (a : Fin (load i) → Guard) (j : Fin 512)
def passesGuard {I : Type} (z : I → Guard) (g : Guard) := ∀ d < 3, ∃ n, test g (z n) d
def ratio {I : Type} (z : I → Guard) :=
 umean Guard (fun g => if passesGuard z g then (1 : ℚ) else 0)
def law (n : ℕ) (f : ℚ → ℚ) := umean (Fin n → Guard) (fun z => f (ratio z))
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
