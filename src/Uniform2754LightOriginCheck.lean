import Uniform2754LightOriginSum
import Uniform2754LightOriginPass

/-! UNTESTED. The whole root numerator uses one table per origin. Only the active splits of each origin require a continuation check. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu


open _root_.Uniform2754.LightOriginFold (fromLanes)

def originCheck (u q : ℕ) (p : Menu) (data : ℕ → ℕ → ℕ → ℕ) (K : LaneTable) (k : ℕ) :=
  checkArrivalTable u 0 q (Paired.Duty.start (Reuse.origin k)) (data k) &&
    (List.range (q-k+1)).all fun n =>
      (List.range (n+1)).all fun e =>
        if data k n e = 0 then true else kernelTile u 0 p false false K k n e

theorem fromLanes_eq (u q : ℕ) (p : Menu) (data : ℕ → ℕ → ℕ → ℕ) (K : LaneTable)
    (ok : ∀ k ≤ q, originCheck u q p data K k = true) :
    fromLanes q u (den u 0) (16*radix 0) p data K = FittedLoad.rootSparseQ u q p := by
  rw [fromLanes, _root_.Uniform2754.LightOriginFold.total, (originFold_step q u _ q).2,
    FittedLoad.rootSparseQ, lightSumTo_eq]
  refine sum_congr rfl fun k hk => ?_
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  have h := ok k le
  simp only [originCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have eq := originPass_eq u q k le p (data k) K h.1 (by
    intro n hn e he nz
    simpa only [if_neg nz] using h.2 n (by omega) e (by omega))
  rw [eq]

#print axioms fromLanes_eq
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
