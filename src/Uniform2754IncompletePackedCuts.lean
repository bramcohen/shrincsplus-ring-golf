import Uniform2754IncompletePackedCheck
import Uniform2754IncompleteWaveAllCuts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteLaw
open _root_.Uniform2754.IncompleteRows (Row)

theorem middleMatches : Matches spec28 midCode := by
  constructor
  · rw [count28]
    decide
  unfold Terminal.edge
  rw [count28]
  exact middlePacked

theorem lastMatches : Matches spec32 lastCode := by
  constructor
  · rw [count32]
    decide
  unfold Terminal.edge
  rw [count32]
  exact lastPacked

theorem cutChecksOfRows {t : ℕ} (A : Row t)
    (mono : ∀ r, Monotone (A.roots.up r)) (wave : Checks A.roots)
    (terminal : Differences A.roots) (price : Enough A.rho) (seed : SeedChecks) :
    CutChecks A :=
  ⟨mono,wave,terminal,price,seed,middleMatches,lastMatches⟩

#print axioms cutChecksOfRows
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut
