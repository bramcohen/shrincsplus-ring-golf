import Uniform2752LargeFirstReadEdgeInterior
import Uniform2752InteriorBandSmallColumn

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Columns Sieve.Large

theorem regular_large (w : Path) (j : ℕ) (v : Interval) (reg : regular w j v) (g : Fin 3) :
    ∑ x, largeArray w j v g x ≤ units g * (rho (v.start-j) / 2048) := by
  rw [Sieve.Large.units,show 4+g.val = 3+g.val+1 by omega,← mul_one_div (rho _)]
  refine regular_column w j v reg (3+g.val) (by omega) _ ?_
  intro x nz
  unfold largeArray at nz ⊢
  split
  · rename_i h
    exact ⟨h.2.1,h.2.2,rfl⟩
  rename_i h
  exact (nz (if_neg h)).elim

theorem regular_small (w : Path) (j : ℕ) (v : Interval) (reg : regular w j v) (g : Fin 3) :
    ∑ x, smallArray w j v (g,x) ≤ Sieve.Small.factor g * (rho (v.start-j) / 2048) := by
  rw [Sieve.Small.factor,show 7+g.val = 6+g.val+1 by omega,← mul_one_div (rho _)]
  refine regular_column w j v reg (6+g.val) (by omega) _ ?_
  intro x nz
  unfold smallArray at nz ⊢
  split
  · rename_i h
    exact ⟨h.1,h.2,rfl⟩
  rename_i h
  exact (nz (if_neg h)).elim

#print axioms regular_large
#print axioms regular_small
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
