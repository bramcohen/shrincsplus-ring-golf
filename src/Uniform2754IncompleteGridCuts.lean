import Uniform2754IncompleteGridTerminal
import Uniform2754IncompleteGridWave
import Uniform2754IncompletePackedCuts
namespace Uniform2754.GridCalc
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open IncompleteRows (Roots lowerNode upperNode)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 9000

open Terminal EarlyCut

theorem differences : Terminal.Differences grid where
  checked a ha r lo hi i bound z :=
    (terminal_ok (by omega : 0 < r) (allTerminal lo hi ha bound z)).1
  later a ha r lo hi i bound z :=
    (terminal_ok (by omega : 0 < r) (allTerminal lo hi ha (Nat.le_of_lt bound) z)).2 bound

theorem gridCuts {t : ℕ} (A : IncompleteRows.Row t) (roots : A.roots = Terminal.grid)
    (price : Enough A.rho) (seed : SeedChecks) : CutChecks A := by
  apply cutChecksOfRows A _ _ _ price seed
  · rw [roots]
    exact gridMono
  · rw [roots]
    exact waveChecks
  · rw [roots]
    exact differences

theorem referenceCuts {t : ℕ} (A : IncompleteRows.Row t) (roots : A.roots = Terminal.grid)
    (rho : A.rho = repairPrice) (seed : SeedChecks) : CutChecks A :=
  gridCuts A roots (by rw [rho]; exact fun _ _ _ => le_rfl) seed

#print axioms referenceCuts
end
end Uniform2754.GridCalc
