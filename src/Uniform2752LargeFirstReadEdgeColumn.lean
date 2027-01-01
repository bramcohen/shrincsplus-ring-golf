import Uniform2752LargeFirstReadEdgeReach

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

theorem first_column (w : Path) (j : ℕ) (v : Interval) (i x : ℕ)
    (nz : firstEdge w j v i x ≠ 0) :
    ∃ d, v.start-j = i+d+2 ∧ d ≤ 9 ∧
      Geometry.reaches (1024+x) (d+1) (destination w j v) ∧
      firstEdge w j v i x ≤ (2^(10-d)-1) * (1/2048) := by
  obtain ⟨ne,le⟩ := first_delta w j v i x nz
  obtain ⟨lo,hi,hit⟩ := Leg.support _ ne
  let f := frame w j
  let a := absolute f i (1024+x)
  change j+1+i < v.start at lo
  change v.start ≤ j+1+i+10 at hi
  change (Reentry.fiber a (v.start-(j+1+i)) v.src).Nonempty at hit
  obtain ⟨d,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show v.start-(j+1+i) ≠ 0 by omega)
  refine ⟨d,by omega,by omega,?_,?_⟩
  · rw [eq] at hit
    have mark : f.atSite i ⟨a,absolute_lt _ _ _⟩ (1024+x) := (absolute_eq _ _ _ _).mpr rfl
    rw [destination,show v.start-j-1 = i+(d+1) by omega]
    exact Sieve.Columns.transfer mark (fiber_reaches hit)
  rw [Leg.exact_charge _ ne] at le
  change firstEdge w j v i x ≤ lagCharge (v.start-(j+1+i)) at le
  rw [eq,lagCharge,show 11-d.succ = 10-d by omega] at le
  rw [mul_one_div]
  simpa only [Nat.cast_sub (show 1 ≤ (2:ℕ)^(10-d) from one_le_pow₀ (by decide)),
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using le

#print axioms first_column
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
