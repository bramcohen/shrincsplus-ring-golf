import Uniform2754LightArrivalShared
import Uniform2754LightTableCapTile

/-! UNTESTED. `ArrivalShared` from tiles: the arrival slices come from `arrivalTile` per `k,x` and the first
four table cap slices from `tableCapTile`; the last cap slice, the tail and the root are as in the structure.
No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

theorem ArrivalShared.of_tiles {F : FittedLoad} {t : Fin 28} {tags : Tags}
    {slots extra hits : Fin 3 → ℕ → ℕ} {T : Arrivals} {i : Fin 3}
    (tiles : ∀ b, 1 ≤ b → b ≤ 6 → ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      FitMenu.arrivalTile (Event.width i) b (t.val+1) (T i b) k x = true)
    (last : ∀ k ≤ t.val+1, FitMenu.capSlice (t.val+1) (4000 * 2^144) (F.base i 0)
      (fun h w => F.last h w * H (t.val+1)) (tags i 0) k = true)
    (next : ∀ m < 4, ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      FitMenu.tableCapTile (Event.width i) (7-(m+1)) (t.val+1) (F.base i (m+1))
        (FitMenu.cached (F.base i) (tags i) m) (T i (7-(m+1))) (tags i (m+1)) k x = true)
    (tail : FitMenu.arrivalTail (Event.width i) (t.val+1) (F.base i 5)
      (FitMenu.cached (F.base i) (tags i) 4) (T i 2) (slots i) (extra i) = true)
    (root : FitMenu.tableRootCaps (Event.width i) (t.val+1) (F.base i 6)
      (FitMenu.twoTagMenu (F.base i 5) (slots i)) (T i 1) (hits i) = true) :
    F.ArrivalShared t tags slots extra hits T i :=
  ⟨fun b lo hi k hk =>
      FitMenu.arrivalSlice_of_tiles _ _ _ _ k (tiles b lo hi k hk), last,
   fun m hm k hk => FitMenu.tableCapSlice_of_tiles _ _ _ _ _ _ _ k (next m hm k hk), tail, root⟩

#print axioms ArrivalShared.of_tiles
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
