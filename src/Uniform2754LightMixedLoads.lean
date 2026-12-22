import Uniform2754LightFittedThree
import Uniform2754LightPackedBudget

/-! UNTESTED. Specialize load three before evaluating the packed sources. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

namespace BankLoad

def mixedLoads (cuts : Thresholds) (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (t : Fin 28) : FittedLoad :=
  if t = 2 then FittedLoad.three (base 2) else packedLoads cuts depth base t

theorem mixed_valid (cuts : Thresholds) (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (t : Fin 28) (flight : 19 ≤ t.val → Reuse.Check grid cuts t) :
    (mixedLoads cuts depth base t).Unpacked t := by
  unfold mixedLoads
  by_cases h : t = 2
  · rw [if_pos h]
    subst t
    have ok := FittedLoad.three_valid (base 2)
    exact ⟨ok.first, ok.terminal, ok.bases, ok.saved, ok.flight⟩
  · rw [if_neg h]
    exact packedAt_valid cuts depth (base t) t flight

#print axioms mixed_valid
end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
