import Uniform2752LargeFirstReadEdgeSum
import Uniform2752InteriorBandSurcharges
import Uniform2752LargeFirstReadEdgeNine
import Uniform2752LargeFirstReadEdgeHit
import Uniform2752LargeFirstReadEdgeTen
import Uniform2752LargeFirstReadEdgeTenColumn
import Uniform2752LargeFirstReadNeighbor

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

theorem regular_direct (w : Path) (j : ℕ) (v : Interval) (reg : regular w j v)
    (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) :
    ∑ x ∈ retained S, arcEdge w j v x / Direct.surcharge x ≤ Direct.direct (v.start-j) / 2048 := by
  have sub : retained S ⊆ S := filter_subset _ _
  have donors : retained S ⊆ Direct.donors :=
    fun _ hx => Sieve.Family.direct_valid (ok (sub hx)) (mem_filter.mp hx).2
  refine arc_sum w j v (retained S) (m.subset sub) Direct.surcharge (Direct.price (v.start-j))
    _ (Direct.Frame.direct_nonneg _) ?_ (fun x _ => arc_price w j v x) ?_
  · exact fun x hx => regular_lag w j v reg _ _ (mem_filter.mp (ok (sub hx))).2
  exact fun T inc minimal hit lo => Direct.direct_sum minimal (inc.trans donors) hit lo
    (regular_range w j v reg)

theorem regular_triple (w : Path) (j : ℕ) (v : Interval) (reg : regular w j v)
    (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) (early : S ⊆ Direct.early) :
    ∑ x ∈ S, arcEdge w j v x ≤ Direct.tripleDirect (v.start-j) / 2048 := by
  have step := arc_sum w j v S m (fun _ => 1) (fun x => (Direct.raw (v.start-j) x : ℚ))
    _ (Direct.Frame.triple_nonneg (v.start-j))
    (fun x hx => regular_lag w j v reg _ _ (mem_filter.mp (ok hx)).2)
    (fun x _ lo nz => by rw [div_one]; exact (arc_support w j v x lo nz).2)
    (fun T inc minimal hit lo => Direct.triple_sum minimal (inc.trans early) hit lo
      (regular_range w j v reg))
  simpa only [div_one] using step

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

theorem nine_single (w : Path) (j : ℕ) (v : Interval) (dest : distant w v.start v.src)
    (nine : v.start-j = 9) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs)
    (sub : S ⊆ Direct.donors) (a : Arc → ℚ) (bound : ℚ) (nn : 0 ≤ bound)
    (price : ∀ x ∈ S, Direct.far x → arcEdge w j v x ≠ 0 → arcEdge w j v x / a x ≤ bound) :
    ∑ x ∈ S, arcEdge w j v x / a x ≤ bound := by
  rw [← sum_subset (filter_subset Direct.far S) (fun x hx out => by
    have z : arcEdge w j v x = 0 := by
      by_contra nz
      exact out (mem_filter.mpr ⟨hx,nine_far w j v dest nine _ _ (mem_filter.mp (ok hx)).2 nz⟩)
    rw [z,zero_div])]
  refine Direct.single nn (Direct.far_one m sub) ?_
  intro x hx
  obtain ⟨mem,far⟩ := mem_filter.mp hx
  by_cases z : arcEdge w j v x = 0
  · rwa [z,zero_div]
  exact price x mem far z

theorem nine_direct (w : Path) (j : ℕ) (v : Interval) (dest : distant w v.start v.src)
    (nine : v.start-j = 9) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) :
    ∑ x ∈ retained S, arcEdge w j v x / Direct.surcharge x ≤ 27 / 2048 := by
  have sub : retained S ⊆ S := filter_subset _ _
  have donors : retained S ⊆ Direct.donors :=
    fun _ hx => Sieve.Family.direct_valid (ok (sub hx)) (mem_filter.mp hx).2
  exact nine_single w j v dest nine _ (m.subset sub) (sub.trans ok) donors
    Direct.surcharge _ (by norm_num) (fun x hx => nine_price w j v nine x (donors hx))

theorem nine_three (w : Path) (j : ℕ) (v : Interval) (dest : distant w v.start v.src)
    (nine : v.start-j = 9) (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs)
    (early : S ⊆ Direct.early) :
    ∑ x ∈ S, arcEdge w j v x ≤ 15 / 2048 := by
  have cap : ∀ x ∈ Direct.early, Direct.raw 9 x ≤ 15 := by decide +kernel
  have bound (x : Arc) (hx : x ∈ S) (_ : Direct.far x) (nz : arcEdge w j v x ≠ 0) :
      arcEdge w j v x / 1 ≤ 15 / 2048 := by
    rw [div_one]
    refine (nine_raw w j v nine x nz).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
    exact_mod_cast cap x (early hx)
  simpa only [div_one] using nine_single w j v dest nine S m ok
    (early.trans Direct.early_sub) (fun _ => 1) (15/2048) (by norm_num) bound

theorem ten_direct (w : Path) (j : ℕ) (v : Interval) (ten : v.start-j = 10)
    (S : Finset Arc) (m : Minimal S) (ok : S ⊆ arcs) :
    ∑ x ∈ retained S, arcEdge w j v x / Direct.surcharge x ≤ 22 / 2048 := by
  have sub : retained S ⊆ S := filter_subset _ _
  have donors : retained S ⊆ Direct.donors :=
    fun _ hx => Sieve.Family.direct_valid (ok (sub hx)) (mem_filter.mp hx).2
  refine arc_sum w j v (retained S) (m.subset sub) Direct.surcharge (Direct.price (v.start-j))
    22 (by norm_num) (fun _ _ _ => ten.ge) (fun x _ => arc_price w j v x) ?_
  intro T inc minimal hit _
  rw [ten] at hit ⊢
  exact ten_any minimal (inc.trans donors) hit

theorem ten_triple (w : Path) (j : ℕ) (v : Interval) (ten : v.start-j = 10)
    (S : Finset Arc) (m : Minimal S) (early : S ⊆ Direct.early) :
    ∑ x ∈ S, arcEdge w j v x ≤ 10 / 2048 := by
  have step := arc_sum w j v S m (fun _ => 1) (fun x => (Direct.raw (v.start-j) x : ℚ))
    10 (by norm_num) (fun _ _ _ => ten.ge)
    (fun x _ lo nz => by rw [div_one]; exact (arc_support w j v x lo nz).2)
    (fun T inc minimal hit _ => by
      rw [ten] at hit ⊢
      exact ten_three minimal (inc.trans early) hit)
  simpa only [div_one] using step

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

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
