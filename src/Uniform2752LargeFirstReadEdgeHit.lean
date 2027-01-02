import Uniform2752LargeFirstReadEdgeInterior
import Uniform2752InteriorBandFrameTable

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

theorem arc_support (w : Path) (j : ℕ) (v : Interval) (x : Arc)
    (lo : 10 ≤ v.start-j) (nz : arcEdge w j v x ≠ 0) :
    Direct.Hit (v.start-j) (destination w j v) x ∧
      arcEdge w j v x ≤ (Direct.raw (v.start-j) x : ℚ) / 2048 := by
  obtain ⟨d,e,hd,reach,h⟩ := first_column w j v x.1.val x.2.val nz
  constructor
  · apply Direct.hit_of_reaches lo (by omega)
    rwa [show v.start-j-1-x.1.val = d+1 by omega]
  rw [Direct.raw,show 12+x.1.val-(v.start-j) = 10-d by omega,
    Nat.cast_sub (show 1 ≤ (2:ℕ)^(10-d) from one_le_pow₀ (by decide))]
  rw [mul_one_div] at h
  simpa only [arcEdge,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using h

theorem arc_price (w : Path) (j : ℕ) (v : Interval) (x : Arc)
    (lo : 10 ≤ v.start-j) (nz : arcEdge w j v x ≠ 0) :
    arcEdge w j v x / Direct.surcharge x ≤ Direct.price (v.start-j) x / 2048 := by
  rw [Direct.price,div_right_comm]
  exact div_le_div_of_nonneg_right (arc_support w j v x lo nz).2
    (zero_le_one.trans (Direct.surcharge_ge _))

#print axioms arc_support
#print axioms arc_price
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
