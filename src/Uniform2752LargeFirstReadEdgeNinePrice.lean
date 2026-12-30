import Uniform2752LargeFirstReadEdgeNine
import Uniform2752LargeFirstReadEdgeHit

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

theorem nine_raw (w : Path) (j : ℕ) (v : Interval) (nine : v.start-j = 9)
    (x : Arc) (nz : arcEdge w j v x ≠ 0) :
    arcEdge w j v x ≤ (Direct.raw 9 x : ℚ) / 2048 := by
  obtain ⟨d,e,_,_,cap⟩ := first_column w j v x.1.val x.2.val nz
  rw [Direct.raw,show 12+x.1.val-9 = 10-d by omega,
    Nat.cast_sub (show 1 ≤ (2:ℕ)^(10-d) from one_le_pow₀ (by decide))]
  rw [mul_one_div] at cap
  simpa only [arcEdge,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using cap

theorem nine_discount : ∀ x ∈ Direct.donors, Direct.far x →
    Direct.raw 9 x * Direct.base x * 1 ≤ 27 * Direct.divisor x := by
  decide +kernel

theorem nine_price (w : Path) (j : ℕ) (v : Interval) (nine : v.start-j = 9)
    (x : Arc) (hx : x ∈ Direct.donors) (far : Direct.far x) (nz : arcEdge w j v x ≠ 0) :
    arcEdge w j v x / Direct.surcharge x ≤ 27 / 2048 := by
  have h : Direct.price 9 x ≤ 27 := by
    simpa using Direct.price_le (by decide : 0 < 1) (nine_discount x hx far)
  refine le_trans ?_ (div_le_div_of_nonneg_right h (by norm_num : (0:ℚ) ≤ 2048))
  rw [Direct.price,div_right_comm]
  exact div_le_div_of_nonneg_right (nine_raw w j v nine x nz)
    (zero_le_one.trans (Direct.surcharge_ge _))

#print axioms nine_price
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
