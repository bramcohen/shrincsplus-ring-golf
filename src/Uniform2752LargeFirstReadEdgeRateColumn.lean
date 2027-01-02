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

theorem rate_column {m : ℕ} (w : Path) (j : ℕ) (v : Interval) (g : Bool)
    (dest : Reads.target w v g) (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 8) (a : Fin m → ℚ)
    (edge : ∀ x, a x ≠ 0 → 0 < x.val ∧ x.val < 2^i ∧ a x = firstEdge w j v i x.val) :
    ∑ x, a x ≤ (2^(i+1)-1) * (interiorRate g (v.start-j) / 2048) := by
  by_cases early : v.start-j < 10
  · have zero (x : Fin m) : a x = 0 := by
      by_contra nz
      obtain ⟨pos,lt,eq⟩ := edge x nz
      rw [eq] at nz
      cases g
      · exact early.not_ge (first_normal w j v i x.val lt.le dest nz)
      have nine : v.start-j = 9 := by
        have := first_guard w j v i x.val lt.le dest nz
        omega
      exact pos.ne' (nine_far w j v dest nine i x.val lt.le nz)
    simp only [zero,sum_const_zero]
    exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
      (div_nonneg (interiorRate_nn _ _) (by norm_num))
  by_cases short : g = true ∧ v.start-j ≤ 10
  · have ten : v.start-j = 10 := le_antisymm short.2 (by omega)
    rw [interiorRate,if_pos short.2,if_pos ⟨short.1,ten⟩]
    exact ten_column w j v ten i lo hi a edge
  have eq : interiorRate g (v.start-j) = Sieve.Columns.rho (v.start-j) := by
    unfold interiorRate
    split
    · have ten : v.start-j = 10 := by omega
      rw [if_neg (fun h => short ⟨h.1,ten.le⟩),Sieve.Columns.rho,if_pos ten]
    rfl
  rw [eq,← mul_one_div (Sieve.Columns.rho _)]
  exact regular_column w j v (short_regular w j v g dest short) i hi a edge

#print axioms rate_column
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
