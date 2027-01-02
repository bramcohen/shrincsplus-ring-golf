import Uniform2752LargeFirstReadEdgeHit
import Uniform2752InteriorBandRemnant
import Uniform2752InteriorBandSurcharges
import Uniform2752LargeFirstReadEdgeInterior
import Uniform2752InteriorBandSmallColumn
import Uniform2752LargeFirstReadEdgeColumn
import Uniform2752LargeFirstReadEdgeMinimum
import Uniform2752LargeFirstReadNeighbor
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

theorem arc_sum (w : Path) (j : ℕ) (v : Interval)
    (S : Finset Arc) (m : Minimal S)
    (a p : Arc → ℚ) (bound : ℚ) (nn : 0 ≤ bound)
    (lag : ∀ x ∈ S, arcEdge w j v x ≠ 0 → 10 ≤ v.start-j)
    (price : ∀ x ∈ S, 10 ≤ v.start-j → arcEdge w j v x ≠ 0 →
      arcEdge w j v x / a x ≤ p x / 2048)
    (table : ∀ T ⊆ S, Minimal T →
      (∀ x ∈ T, Direct.Hit (v.start-j) (destination w j v) x) →
      10 ≤ v.start-j → ∑ x ∈ T, p x ≤ bound) :
    ∑ x ∈ S, arcEdge w j v x / a x ≤ bound / 2048 := by
  let T := S.filter fun x => arcEdge w j v x ≠ 0
  have sub : T ⊆ S := filter_subset _ _
  have nz (x : Arc) (hx : x ∈ T) : arcEdge w j v x ≠ 0 := (mem_filter.mp hx).2
  rw [← sum_subset sub (fun x hx out => by
    rw [show arcEdge w j v x = 0 from by
      by_contra ne
      exact out (mem_filter.mpr ⟨hx,ne⟩),zero_div])]
  by_cases pos : T.Nonempty
  · obtain ⟨x,hx⟩ := pos
    have lo := lag x (sub hx) (nz x hx)
    refine (sum_le_sum fun x hx => price x (sub hx) lo (nz x hx)).trans ?_
    rw [← sum_div]
    exact div_le_div_of_nonneg_right (table T sub (m.subset sub)
      (fun x hx => (arc_support w j v x lo (nz x hx)).1) lo) (by norm_num)
  rw [not_nonempty_iff_eq_empty.mp pos,sum_empty]
  exact div_nonneg nn (by norm_num)

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large Sieve.Large.Direct

theorem double_hit {x : Arc} {r : ℤ} (hit : Hit 10 r x) : Hit 11 (2*r) x := by
  obtain ⟨_,z,a,b,e⟩ := hit
  have eq : Geometry.size (11-2-x.1.val) = 2 * Geometry.size (10-2-x.1.val) := by
    rw [show 11-2-x.1.val = 10-2-x.1.val+1 by omega,Geometry.size_succ]
  refine ⟨by omega,2*z,?_,?_,?_⟩
  · unfold Direct.left at a ⊢
    rw [eq,mul_left_comm]
    omega
  · unfold Direct.right at b ⊢
    rw [eq,mul_left_comm]
    omega
  unfold Geometry.same at *
  rw [Int.mul_emod,e,← Int.mul_emod]

theorem double_raw (x : Arc) :
    (raw 10 x : ℚ) = 2 * (raw 11 x : ℚ) + 1 := by
  have eq : ∀ i : Fin 6, (2^(12+i.val-10)-1 : ℕ) = 2*(2^(12+i.val-11)-1)+1 := by
    decide +kernel
  exact_mod_cast eq x.1

theorem double_price (x : Arc) : Direct.price 10 x ≤ 2 * Direct.price 11 x + 1 := by
  unfold Direct.price
  rw [double_raw,add_div,mul_div_assoc]
  exact add_le_add le_rfl (div_le_one_of_le₀ (surcharge_ge x)
    (zero_le_one.trans (surcharge_ge x)))

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large Sieve.Large.Direct
variable {S : Finset Arc} {r : ℤ}

theorem ten_any (m : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 10 r x) :
    ∑ x ∈ S, Direct.price 10 x ≤ 22 := by
  have twice := fun x hx => double_hit (hit x hx)
  have count : (S.card : ℚ) ≤ 2 := by exact_mod_cast at_most_two m sub twice
  have bound := eleven_sum m sub twice
  refine (sum_le_sum fun x _ => double_price x).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith

theorem ten_three (m : Minimal S) (sub : S ⊆ Direct.early) (hit : ∀ x ∈ S, Hit 10 r x) :
    ∑ x ∈ S, (raw 10 x : ℚ) ≤ 10 := by
  have twice := fun x hx => double_hit (hit x hx)
  have count : (S.card : ℚ) ≤ 2 := by exact_mod_cast at_most_two m (sub.trans early_sub) twice
  have bound : ∑ x ∈ S, (raw 11 x : ℚ) ≤ 4 :=
    triple_sum m sub twice (by decide) (fun h => by omega)
  simp only [double_raw,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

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

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

theorem ten_ratio (i : ℕ) (lo : 3 ≤ i) :
    (2:ℚ)^(i+2)-1 ≤ (2^(i+1)-1)*(31/15) := by
  have h : (2:ℚ)^4 ≤ 2^(i+1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ _ (i+1)]
  linarith

theorem ten_column {m : ℕ} (w : Path) (j : ℕ) (v : Interval) (ten : v.start-j = 10)
    (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 8) (a : Fin m → ℚ)
    (edge : ∀ x, a x ≠ 0 → 0 < x.val ∧ x.val < 2^i ∧ a x = firstEdge w j v i x.val) :
    ∑ x, a x ≤ (2^(i+1)-1) * ((31/15) / 2048) := by
  let S := univ.filter fun x => a x ≠ 0
  have data (x : Fin m) (hx : x ∈ S) :
      0 < (x.val : ℤ) ∧ (x.val : ℤ) < Geometry.size i ∧
      Geometry.reaches (1024+x.val) (8-i+1) (destination w j v) ∧
      a x ≤ (2^(i+1)-1) * ((31/15) / 2048) := by
    have nz := (mem_filter.mp hx).2
    obtain ⟨pos,lt,eq⟩ := edge x nz
    rw [eq] at nz ⊢
    obtain ⟨d,e,_,reach,cap⟩ := first_column w j v i x.val nz
    refine ⟨by exact_mod_cast pos,by unfold Geometry.size; exact_mod_cast lt,?_,?_⟩
    · rwa [show 8-i = d by omega]
    rw [show 10-d = i+2 by omega,mul_one_div] at cap
    rw [← mul_div_assoc]
    exact cap.trans (div_le_div_of_nonneg_right (ten_ratio i lo) (by norm_num))
  have count : S.card ≤ 1 :=
    Sieve.Columns.count S (show 10 = i+(8-i)+2 by omega) (fun x hx =>
      ⟨(data x hx).1,(data x hx).2.1,(data x hx).2.2.1⟩)
  rw [← sum_subset (subset_univ S) (fun x _ out => by simpa [S] using out)]
  refine (sum_le_sum fun x hx => (data x hx).2.2.2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (by norm_num)) (by exact_mod_cast count)

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

theorem distant_nine (w : Path) (j : ℕ) (v : Interval)
    (dest : distant w v.start v.src) (nine : v.start-j = 9) :
    768 ≤ destination w j v ∧ destination w j v ≤ 2048 := by
  obtain ⟨z,l,u,h⟩ := distant_shift w v.start v.src (j+1) dest (by omega)
  rw [show v.start-(j+1) = 8 by omega,w.follows] at h
  have bits : bitWord w (j+1) 8 < 256 := small _ _
  unfold destination BoundaryFrame.frame Geometry.orient Sibling
  rw [nine]
  cases dir : w.dir j <;>
    simp only [dir,step,Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,
      Bool.false_eq_true,if_true,if_false] at h ⊢ <;>
    norm_num [Geometry.size] at h ⊢ <;> omega

theorem nine_far (w : Path) (j : ℕ) (v : Interval)
    (dest : distant w v.start v.src) (nine : v.start-j = 9)
    (i x : ℕ) (hx : x ≤ 2^i) (nz : firstEdge w j v i x ≠ 0) : x = 0 := by
  obtain ⟨d,e,_,reach,_⟩ := first_column w j v i x nz
  obtain ⟨z,l,u,h⟩ := Geometry.lift reach
  have ed : i+d = 7 := by omega
  have top : Geometry.size d * Geometry.size i = 128 := by
    rw [← Geometry.size_add,show d+i=7 by omega]
    rfl
  have limit : Geometry.size d ≤ 128 := by
    exact pow_le_pow_right₀ (a := (2:ℤ)) (by decide) (show d ≤ 7 by omega)
  have a : 0 ≤ Geometry.size d := le_trans (by decide : (0:ℤ) ≤ 1) (Geometry.size_pos d)
  by_contra bad
  have low := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ x by omega) a
  have high := mul_le_mul_of_nonneg_left (show (x:ℤ) ≤ Geometry.size i by
    unfold Geometry.size; exact_mod_cast hx) a
  rw [top] at high
  rw [mul_one] at low
  rw [mul_assoc] at l u
  obtain ⟨left,right⟩ := distant_nine w j v dest nine
  unfold Geometry.same at h
  rw [Int.emod_eq_of_lt (by omega : 0 ≤ z) (by omega : z < 2049),
    Int.emod_eq_of_lt (by omega : 0 ≤ destination w j v) (by omega)] at h
  omega

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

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

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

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

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open BoundaryFrame Donor
namespace Board

open Sieve.Large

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

end Board
end
noncomputable section
open Finset SweepMatrix Contacts Paths Cases Refresh Retained.Prefix
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
