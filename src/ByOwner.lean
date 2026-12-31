import RootLedger
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Measure Finset RootBudget
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
structure Split (i : Fin 31) where
 B : Type
 A : Type
 [fb : Fintype B]
 [fa : Fintype A]
 unpack : Hist i ≃ B × A
attribute [instance] Split.fb Split.fa
variable {i : Fin 31}
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger
