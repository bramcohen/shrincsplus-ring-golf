import Uniform2754LightOriginFactor
import Uniform2754LightRootHits

/-! UNTESTED. A fixed pair of occupancy bases determines all root kernels. Share them over loads and all choices of the 24 hit prices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu


open _root_.Uniform2754.LightOriginFold (core)

theorem rootKernel_transfer (u : ℕ) (base p : Menu) (hits : ℕ → ℕ)
    (K : LaneTable) (k : ℕ)
    (same : ∀ g < 6, ∀ j < 2, base g j = p g j)
    (ok : kernelTile u 0 base false false K k 0 0 = true) :
    kernelTile u 0 (rootMenu p hits) false false K k 0 0 = true := by
  rw [kernelTile_iff] at ok ⊢
  intro g hg d hd
  rw [ok g hg d hd]
  simp only [laneKernel, same g hg 0 (by decide), same g hg 1 (by decide),
    rootMenu, if_pos (by decide : (0 : ℕ) < 2), if_pos (by decide : (1 : ℕ) < 2)]

theorem rootCore_shared {u top : ℕ} {base : Menu} {K : LaneTable}
    (ok : ∀ k ≤ top, kernelTile u 0 base false false K k 0 0 = true)
    (q : ℕ) (size : q ≤ top) (p : Menu) (hits : ℕ → ℕ)
    (same : ∀ g < 6, ∀ j < 2, base g j = p g j) :
    FittedLoad.rootSparseQ u q (rootMenu p hits) = (den u 0)^q *
      core q u (16*radix 0) (fun g d => hits (4*g+d)) (fun k => K k 0 0) := by
  have read : (fun g d => rootMenu p hits g (4+16*d)) = fun g d => hits (4*g+d) := by
    funext g d
    rw [rootMenu, if_neg (by omega), show (4+16*d-4)/16=d by omega]
  rw [origin_core u q _ K (fun k hk =>
    rootKernel_transfer u base p hits K k same (ok k (hk.trans size))), read]

#print axioms rootCore_shared
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
