import Uniform2752LargeFirstReadEdgeRate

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

theorem before_nine (w : Path) (j : ℕ) (v : Interval) (dest : distant w v.start v.src)
    (lt : v.start-j < 9) (x : Arc) (hx : x ∈ arcs) : arcEdge w j v x = 0 := by
  by_contra nz
  exact lt.not_ge (first_guard w j v _ _ (mem_filter.mp hx).2 dest nz)

theorem rate_direct (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : Reads.target w v g) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) :
    ∑ x ∈ retained S, arcEdge w j v x / Direct.surcharge x ≤
      directRate false g (v.start-j) / 2048 := by
  unfold directRate
  split
  · rename_i short
    have far : distant w v.start v.src := by simpa [Reads.target,short.1] using dest
    split
    · exact ten_direct w j v (by assumption) S m ok
    split
    · exact nine_direct w j v far (by assumption) S m ok
    have lt : v.start-j < 9 := by have := short.2; omega
    rw [sum_eq_zero (fun x hx => by
      rw [before_nine w j v far lt x (ok (mem_filter.mp hx).1),zero_div]),zero_div]
  rename_i other
  exact regular_direct w j v (short_regular w j v g dest other) S m ok

theorem rate_triple (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : Reads.target w v g) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs)
    (early : S ⊆ Direct.early) :
    ∑ x ∈ S, arcEdge w j v x ≤ directRate true g (v.start-j) / 2048 := by
  unfold directRate
  split
  · rename_i short
    have far : distant w v.start v.src := by simpa [Reads.target,short.1] using dest
    split
    · exact ten_triple w j v (by assumption) S m early
    split
    · exact nine_three w j v far (by assumption) S m ok early
    have lt : v.start-j < 9 := by have := short.2; omega
    rw [sum_eq_zero (fun x hx => before_nine w j v far lt x (ok hx)),zero_div]
  rename_i other
  exact regular_triple w j v (short_regular w j v g dest other) S m ok early

#print axioms rate_direct
#print axioms rate_triple
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
