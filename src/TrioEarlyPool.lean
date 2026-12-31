import TrioEarlySites
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
abbrev Batch (q : ℕ) := Fin q → Draw
structure Rates where
 p : ℚ
 m : ℚ
 raw : ℚ
 alt : ℚ
 fixed : ℚ
 other : ℚ
variable {q : ℕ}
structure Pool (q : ℕ) where
 A : Fin q → Draw → ℚ
 V : Fin q → Draw → ℚ
 T : Fin q → Draw → ℚ
 F : Fin q → Batch q → ℚ
 E : Fin q → Fin q → Batch q → ℚ
variable {S : Finset (Fin q)} {r : Rates} {P : Pool q}
end Early
end Window
end
end Short2755.Primary.TrioCross
