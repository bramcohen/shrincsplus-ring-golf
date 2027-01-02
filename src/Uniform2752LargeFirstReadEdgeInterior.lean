import Uniform2752LargeFirstReadEdgeColumn
import Uniform2752LargeFirstReadEdgeMinimum
import Uniform2752LargeFirstReadBoardArrays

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

open Sieve.Columns

def regular (w : Path) (j : ℕ) (v : Interval) :=
  normalTarget w v.start v.src ∨ 11 ≤ v.start-j

theorem regular_range (w : Path) (j : ℕ) (v : Interval) (reg : regular w j v)
    (ten : v.start-j = 10) : 1536 ≤ destination w j v ∧ destination w j v ≤ 2048 :=
  normal_ten w j v (reg.resolve_right (by omega)) ten

theorem regular_lag (w : Path) (j : ℕ) (v : Interval) (reg : regular w j v)
    (i x : ℕ) (hx : x ≤ 2^i) (nz : firstEdge w j v i x ≠ 0) : 10 ≤ v.start-j :=
  reg.elim (fun h => first_normal w j v i x hx h nz) (fun h => by omega)

theorem regular_column {m : ℕ} (w : Path) (j : ℕ) (v : Interval) (reg : regular w j v)
    (i : ℕ) (hi : i ≤ 8) (a : Fin m → ℚ)
    (edge : ∀ x, a x ≠ 0 → 0 < x.val ∧ x.val < 2^i ∧ a x = firstEdge w j v i x.val) :
    ∑ x, a x ≤ (2^(i+1)-1) * (rho (v.start-j) * (1/2048)) := by
  by_cases lo : 10 ≤ v.start-j
  · refine Sieve.Columns.column hi lo (regular_range w j v reg) (by norm_num) ?_
    intro x nz
    obtain ⟨pos,lt,eq⟩ := edge x nz
    refine ⟨by exact_mod_cast pos,by unfold Geometry.size; exact_mod_cast lt,?_⟩
    rw [eq] at nz ⊢
    exact first_column w j v i x.val nz
  have zero (x : Fin m) : a x = 0 := by
    by_contra nz
    obtain ⟨_,lt,eq⟩ := edge x nz
    rw [eq] at nz
    exact lo (regular_lag w j v reg i x.val lt.le nz)
  simp only [zero,sum_const_zero]
  exact mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (mul_nonneg (rho_nonneg _) (by norm_num))

#print axioms regular_column
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
