import Uniform2752LargeFirstReadEdgeReach
import Uniform2752LargeFirstReadBand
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

theorem normal_ten (w : Path) (j : ℕ) (v : Interval)
    (dest : normalTarget w v.start v.src) (ten : v.start-j = 10) :
    1536 ≤ destination w j v ∧ destination w j v ≤ 2048 := by
  obtain ⟨b,g,p,eq,span⟩ := dest
  have placed := placed_shift w b g v.src p (j+1) (by omega)
  rw [show b-(j+1)+g = 9 by omega] at placed
  obtain ⟨x,hx,h⟩ := placed
  rw [w.follows] at h
  unfold destination BoundaryFrame.frame Geometry.orient Sibling
  rw [ten]
  change x ≤ 512 at hx
  cases dir : w.dir j <;>
    simp only [dir,step,Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false,
      Bool.false_eq_true,if_true,if_false] at h ⊢ <;>
    norm_num [Geometry.size] at h ⊢ <;> omega

theorem first_placed (w : Path) (j i x : ℕ) (hx : x ≤ 2^i) :
    placed w j (i+1) (markerPoint w j i x).dst := by
  let y : Site := ⟨absolute (frame w j) i (1024+x),absolute_lt _ _ _⟩
  exact placed_first w j i y x (by positivity) (by unfold Geometry.size; exact_mod_cast hx)
    ((absolute_eq _ _ _ _).mpr rfl)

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

theorem first_normal (w : Path) (j : ℕ) (v : Interval) (i x : ℕ) (hx : x ≤ 2^i)
    (dest : normalTarget w v.start v.src) (nz : firstEdge w j v i x ≠ 0) :
    10 ≤ v.start-j := by
  let b := markerPoint w j i x
  exact normal_min w j (i+1) (leg b v) (first_placed w j i x hx)
    (show j+1+i = j+(i+1) by omega) dest (first_delta w j v i x nz).1

theorem first_guard (w : Path) (j : ℕ) (v : Interval) (i x : ℕ) (hx : x ≤ 2^i)
    (dest : distant w v.start v.src) (nz : firstEdge w j v i x ≠ 0) :
    9 ≤ v.start-j := by
  let b := markerPoint w j i x
  exact guard_placed_min w j (i+1) (leg b v) (first_placed w j i x hx)
    (show j+1+i = j+(i+1) by omega) dest (first_delta w j v i x nz).1

end Board
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
