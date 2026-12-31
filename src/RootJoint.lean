import ByOwner
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Measure Finset RootBudget RootPrice
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
abbrev L (r : Fin 15) := Fin (2 ^ roundL r)
abbrev W (r : Fin 15) := Fin (roundN r)
abbrev Front := Fin 64 × ((r : Fin 14) → L r.castSucc) × ((r : Fin 14) → W r.castSucc)
abbrev Guard := L (Fin.last 14) × W (Fin.last 14)
def attach (f : Front) (g : Guard) : Choice :=
 ⟨f.1,Fin.snoc (α := L) f.2.1 g.1,Fin.snoc (α := W) f.2.2 g.2⟩
variable {f : Front} {g h : Guard} {U r : ℕ}
theorem early (U : ℕ) (hr : r < 14) : code U r < 14 := by
 match r with
 | 0 | 1 | 2 | 3 => simp [code] <;> split <;> decide
 | n+4 => exact hr
variable {q : ℕ} (b : Fin q → Front) (a c : Fin q → Guard)
variable (i : Fin 31) (v : Fin (load i) → Front) (x y : Fin (load i) → Guard)
variable {I A : Type}
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
