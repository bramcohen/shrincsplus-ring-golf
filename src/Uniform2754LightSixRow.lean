import Uniform2754LightSixSide
import Uniform2754LightOriginCore

/-! UNTESTED. Direct group selection avoids constructing a 24-entry matrix per origin. Only slots at or below the current origin are read. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu


open _root_.Uniform2754.LightOriginFold (Reader sixRow)

theorem sixRow_eq {u : ℕ} {p : Menu} {K : LaneTable} {k : ℕ}
    (tile : kernelTile u 0 p false false K k 0 0 = true)
    (hits : ℕ → ℕ) (W : Reader) (ok : ReadsRoot W k) :
    _root_.Uniform2754.LightOriginFold.dot (fun g d => hits (4*g+d)) (K k 0 0) =
      sixRow p hits W k := by
  have remove (v a : ℕ) : (if v = 0 then 0 else a*v) = a*v := by
    by_cases h : v = 0 <;> simp [h]
  have entries := (kernelTile_root u p K k).mp tile
  simp only [_root_.Uniform2754.LightOriginFold.dot, remove, sixRow, lightSumTo_eq]
  refine Eq.trans ?_ ((slot_group_dependent k
    (fun g s h t => rootWord k s h t * (p g 0 ^ s * p g 1 ^ (k-s)))
    (fun g d => hits (4*g+d))).trans ?_)
  · refine sum_congr rfl fun g hg => sum_congr rfl fun d hd => ?_
    rw [entries g (mem_range.mp hg) d (mem_range.mp hd)]
  · refine sum_congr rfl fun s hs => ?_
    have le := Nat.le_of_lt_succ (mem_range.mp hs)
    rw [lightBoolSum, sixSide_eq p hits W k s ok le false, sixSide_eq p hits W k s ok le true]

#print axioms sixRow_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
