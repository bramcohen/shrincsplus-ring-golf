import Uniform2754LightSixRow
import Uniform2754LightRootCoreShared

/-! UNTESTED. A single reader certified through the maximum load suffices across all widths, bases and hit prices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu


open _root_.Uniform2754.LightOriginFold (Reader sixCore)

theorem sixCore_eq {u q : ℕ} {p : Menu} {K : LaneTable}
    (tiles : ∀ k ≤ q, kernelTile u 0 p false false K k 0 0 = true)
    (hits : ℕ → ℕ) (W : Reader) (ok : ∀ k ≤ q, ReadsRoot W k) :
    _root_.Uniform2754.LightOriginFold.core q u (16*radix 0)
      (fun g d => hits (4*g+d)) (fun k => K k 0 0) =
      sixCore q u (16*radix 0) p hits W := by
  unfold _root_.Uniform2754.LightOriginFold.core sixCore _root_.Uniform2754.LightOriginFold.total
  rw [(originFold_step q _ _ q).2, (originFold_step q _ _ q).2]
  refine sum_congr rfl fun k hk => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [sixRow_eq (tiles k le) hits W (ok k le)]

theorem rootSparseQ_six (u q : ℕ) (p : Menu) (hits : ℕ → ℕ) (W : Reader)
    (ok : ∀ k ≤ q, ReadsRoot W k) :
    FittedLoad.rootSparseQ u q (rootMenu p hits) =
      (den u 0)^q * sixCore q u (16*radix 0) p hits W := by
  let K := laneKernel u 0 p false false
  have tiles : ∀ k ≤ q, kernelTile u 0 p false false K k 0 0 = true := by
    intro k _
    exact (kernelTile_iff _ _ _ _ _ _ _ _ _).mpr (fun _ _ _ _ => rfl)
  rw [rootCore_shared tiles q le_rfl p hits (fun _ _ _ _ => rfl), sixCore_eq tiles hits W ok]

#print axioms rootSparseQ_six
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
