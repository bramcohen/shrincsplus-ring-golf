import Uniform2754LightLocalBudget

/-! UNTESTED. The candidate stores only source prices. All bank internals
and every entry outside the legal window domain are unconstrained. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def upperSources (F : FittedLoad) (first : Window → ℕ) (last : Bool → Window → ℕ) :=
  { F with first := first, last := last }

theorem Unpacked.upper {F : FittedLoad} {t : Fin 28} (ok : F.Unpacked t)
    (first : Window → ℕ) (last : Bool → Window → ℕ)
    (low : ∀ w, domain (t.val+1) w → F.first w ≤ first w)
    (high : ∀ h w, domain (t.val+1) w → F.last h w ≤ last h w) :
    (F.upperSources first last).Unpacked t := by
  refine ⟨?_, ?_, ok.bases, ok.saved, ok.flight⟩
  · intro i w hw
    exact (ok.first i w hw).trans (Nat.mul_le_mul_right _ (low w hw))
  · intro i h w hw
    exact (ok.terminal i h w hw).trans (Nat.mul_le_mul_right _ (high h w hw))

#print axioms Unpacked.upper
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
