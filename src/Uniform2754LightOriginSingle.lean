import Uniform2754LightOriginPass
import Uniform2754LightOriginZero

/-! UNTESTED. At an origin the full triangular split loop reduces to its first term. There is one kernel check per origin. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu


theorem origin_single (u q k : ℕ) (hk : k ≤ q) (p : Menu) (K : LaneTable)
    (ok : kernelTile u 0 p false false K k 0 0 = true) :
    sparsePass u 0 q p false false (Paired.Duty.start (Reuse.origin k)) =
      (den u 0)^q * (16*radix 0)^(q-k) *
        kernelPrice q p K (Paired.Duty.start (Reuse.origin k)) 0 0 := by
  let w := Paired.Duty.start (Reuse.origin k)
  let T : WeightTable := fun _ => originDigit
  have live : ∀ n ≤ q-k, ∀ e ≤ n, originDigit n e ≠ 0 →
      kernelTile u 0 p false false K k n e = true := by
    intro n _ e he nz
    by_cases z : n = 0
    · subst n
      have : e = 0 := by omega
      subst e
      exact ok
    · exact False.elim (nz (by simp [originDigit, z]))
  rw [← originPass_eq u q k hk p originDigit K (origin_arrival_check u q k) live,
    _root_.Uniform2754.LightPriceDigits.splitPass_eq]
  refine (pairedPass_lanes u 0 q p T K w).symm.trans ?_
  rw [pairedPass, lightSumTo_eq, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [_root_.Uniform2754.LightCost.sumTo, T, originDigit, weightKey, w, Paired.Duty.start, Reuse.origin]
  · intro n _ hn
    simp [T, originDigit, hn, lightSumTo_eq]

#print axioms origin_single
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
