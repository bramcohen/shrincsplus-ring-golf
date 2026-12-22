import Uniform2754LightEndLanes
import Uniform2754LightSplitPrefix

/-! UNTESTED. Each origin has zero older counts and tags. Only its own arrival table is needed and zero arrivals need no kernel checks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu


open _root_.Uniform2754.LightPriceDigits (splitPass splitPass_eq)

theorem originPass_eq (u q k : ℕ) (hk : k ≤ q) (p : Menu)
    (data : ℕ → ℕ → ℕ) (K : LaneTable)
    (arr : checkArrivalTable u 0 q (Paired.Duty.start (Reuse.origin k)) data = true)
    (live : ∀ n ≤ q-k, ∀ e ≤ n, data n e ≠ 0 → kernelTile u 0 p false false K k n e = true) :
    splitPass (den u 0) (16*radix 0) q k 0 0 0 0 p data (K k) =
      sparsePass u 0 q p false false (Paired.Duty.start (Reuse.origin k)) := by
  let w := Paired.Duty.start (Reuse.origin k)
  have hw : domain q w := by
    simp [w, domain, Reuse.Later.valid, Paired.Duty.start, Reuse.origin] <;> omega
  let T : WeightTable := fun _ => data
  have key (n : ℕ) : weightKey q n w = w := by
    simp [weightKey, w, Paired.Duty.start, Reuse.origin]
  rw [splitPass_eq]
  refine (pairedPass_lanes u 0 q p T K w).symm.trans ?_
  refine (pairedPass_table (p := p) (i := false) (j := false) w hw ?_).trans
    (tablePass_eq u 0 q p false false w data arr 0)
  intro n hn e he nz
  rw [key]
  exact kernelPrice_read w n e (live n hn e he nz)

#print axioms originPass_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
