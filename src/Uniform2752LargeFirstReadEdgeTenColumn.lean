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

#print axioms ten_column
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
