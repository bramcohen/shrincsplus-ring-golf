import Uniform2754IncompleteTerminalRound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1

theorem gridZero (n : ℕ) : Terminal.grid.up n 0 = 0 := by
  let s := Terminal.tier n 0
  have hs : 0 < s := Terminal.tierPos n 0
  change (RootGrid.roots s hs).up n 0 = 0
  by_cases hn : 0 < n
  · exact le_antisymm (by
      simpa only [Nat.cast_zero,zero_div] using
        RootGrid.upper s hs (i := 0) (x := 0) hn zero_le) zero_le
  simp [RootGrid.roots,hn]

theorem chordZero (r : ℕ) {z : ℕ → ℚ≥0} (zero : ∀ e, z e = 0) :
    chord Terminal.grid r z = 0 := by
  unfold chord
  split
  · exact zero _
  split
  · rfl
  dsimp only
  have endStep (lo hi n d : ℕ) :
      (if n = 0 then z lo else Terminal.grid.up d (z lo ^ (d-n) * z hi ^ n)) = 0 := by
    split
    · exact zero _
    rename_i h
    rw [zero hi,zero_pow h,mul_zero,gridZero]
  exact endStep _ _ _ _

#print axioms chordZero
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
