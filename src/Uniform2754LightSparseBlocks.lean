import Uniform2754LightSparsePass
import Uniform2754LightLiveCache

/-! UNTESTED. A contiguous cache block can read each field directly
by group and tag, without going through the restored menu interface. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3200000
namespace FitMenu

def sparseBlock (u b q : ℕ) (base prev : Menu) (tags : ℕ → ℕ) (start len : ℕ) :=
  let f := need q (1000 * advanceUnit u b q 1) base
    (fun h w => 999 * sparsePass u b q prev h true w)
  (List.range len).all fun i =>
    let n := start+i
    tags n == liveField f q (n/64) (n%64)

theorem checkTags_of_sparseBlock (u b q : ℕ) (base prev : Menu)
    (tags : ℕ → ℕ) (start len : ℕ) (inside : start+len ≤ 384)
    (ok : sparseBlock u b q base prev tags start len = true) :
    checkTags tags (liveStep u b q base prev) start len = true := by
  simp only [sparseBlock, sparsePass_stage, List.all_eq_true, List.mem_range, beq_iff_eq] at ok
  rw [checkTags_iff]
  intro n lo hi
  have e := ok (n-start) (by omega)
  rw [Nat.add_sub_of_le lo, liveField_eq _ q (n/64) (n%64) (by omega) (by omega)] at e
  rw [liveStep, liveFit_eq, fit, if_neg (by omega)]
  exact e

#print axioms checkTags_of_sparseBlock
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
