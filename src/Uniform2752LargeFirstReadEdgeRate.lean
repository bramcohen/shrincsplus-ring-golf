import Uniform2752LargeFirstReadEdgeTenColumn
import Uniform2752LargeFirstReadEdgeNineThree
import Uniform2752LargeFirstReadEdgeTenSum
import Uniform2752LargeFirstReadEdgeDirect
import Uniform2752LargeFirstReadNeighbor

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

open Sieve.Large

def interiorRate (g : Bool) (n : ℕ) : ℚ :=
  if n ≤ 10 then (if g ∧ n = 10 then 31/15 else 0) else Sieve.Columns.rho n

def directRate (b g : Bool) (n : ℕ) : ℚ :=
  if g ∧ n ≤ 10 then
    if n = 10 then (if b then 10 else 22)
    else if n = 9 then (if b then 15 else 27) else 0
  else if b then Direct.tripleDirect n else Direct.direct n

theorem interiorRate_nn (g : Bool) (n : ℕ) : 0 ≤ interiorRate g n := by
  unfold interiorRate
  split
  · split <;> norm_num
  exact Sieve.Columns.rho_nonneg _

theorem directRate_nn (b g : Bool) (n : ℕ) : 0 ≤ directRate b g n := by
  unfold directRate
  split
  · split_ifs <;> norm_num
  split
  · exact Direct.Frame.triple_nonneg _
  exact Direct.Frame.direct_nonneg _

theorem short_regular (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : Reads.target w v g) (other : ¬ (g = true ∧ v.start-j ≤ 10)) : regular w j v := by
  cases g
  · exact Or.inl dest
  exact Or.inr (Nat.lt_of_not_ge (fun h => other ⟨rfl,h⟩))

#print axioms short_regular
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
