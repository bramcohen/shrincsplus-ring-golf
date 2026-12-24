import Uniform2754LightInteriorSix
import Uniform2754LightSlicedFixedBridge

/-! UNTESTED. `kindAt u 6 = 4` for every `u`, so `widthAt (kindAt u 6) = 16` and `blockAt (kindAt u 6) = 2`;
`interiorSix_eq` is then `interiorFull_eq` with those constants, `threeInterior u w` for every width `u`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open Paired.RapidRank
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

open _root_.Uniform2754.LightInteriorSix (interiorSix)

theorem kind_six (u : ℕ) : kindAt u 6 = 4 := by
  unfold kindAt
  simp

theorem width_six (u : ℕ) : widthAt (kindAt u 6) = 16 := by
  rw [kind_six]
  rfl

theorem block_six (u : ℕ) : blockAt (kindAt u 6) = 2 := by
  rw [kind_six]
  rfl

theorem interiorSix_eq (u : ℕ) (w : Window) :
    interiorSix w.k w.x w.y w.z w.ty w.tz = threeInterior u w := by
  have h := interiorFull_eq u w
  rw [width_six, block_six] at h
  exact h

#print axioms kind_six
#print axioms interiorSix_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
