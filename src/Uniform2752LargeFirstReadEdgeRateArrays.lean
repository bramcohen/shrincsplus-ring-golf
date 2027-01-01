import Uniform2752LargeFirstReadEdgeRateColumn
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

theorem rate_large (w : Path) (j : ℕ) (v : Interval) (b : Bool) (dest : Reads.target w v b) (g : Fin 3) :
    ∑ x, largeArray w j v g x ≤ units g * (interiorRate b (v.start-j) / 2048) := by
  rw [Sieve.Large.units,show 4+g.val = 3+g.val+1 by omega]
  refine rate_column w j v b dest (3+g.val) (by omega) (by omega) _ ?_
  intro x nz
  unfold largeArray at nz ⊢
  split
  · rename_i h
    exact ⟨h.2.1,h.2.2,rfl⟩
  rename_i h
  exact (nz (if_neg h)).elim

theorem rate_small (w : Path) (j : ℕ) (v : Interval) (b : Bool) (dest : Reads.target w v b) (g : Fin 3) :
    ∑ x, smallArray w j v (g,x) ≤ Sieve.Small.factor g * (interiorRate b (v.start-j) / 2048) := by
  rw [Sieve.Small.factor,show 7+g.val = 6+g.val+1 by omega]
  refine rate_column w j v b dest (6+g.val) (by omega) (by omega) _ ?_
  intro x nz
  unfold smallArray at nz ⊢
  split
  · rename_i h
    exact ⟨h.1,h.2,rfl⟩
  rename_i h
  exact (nz (if_neg h)).elim

#print axioms rate_large
#print axioms rate_small
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
