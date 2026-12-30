import Uniform2752LargeFirstReadEdgeColumn
import Uniform2752LargeFirstReadEdgeMinimum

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

#print axioms distant_nine
#print axioms nine_far
end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
