import Uniform2754LightSlicedFixed
import Uniform2754LightIncomingFixedBridge
import Uniform2754LightBroadMatrix

/-! UNTESTED. Bridge from `slicedFixed` to `slicedWord 5 u 6 k e l s false false false t` through
`slicedWord_light`, then `interiorFull_eq`: the fully Init-only interior fee equals `threeInterior u w`
with `wA = widthAt (kindAt u 6)` and `bA = blockAt (kindAt u 6)`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open Paired.RapidRank
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

open _root_.Uniform2754.LightSlicedFixed (slicedFixed interiorFull)
open _root_.Uniform2754.LightIncomingFixed (incomingFixed unpackAt)

theorem slicedWord_fixed (u k e l s : ℕ) (t : Fin 4) :
    slicedWord 5 u 6 k e l s false false false t =
      slicedFixed (widthAt (kindAt u 6)) (blockAt (kindAt u 6)) k e l s t.val := by
  rw [slicedWord_light]
  unfold slicedFixed
  split <;> simp only [unpack_fixed]

theorem interiorFull_eq (u : ℕ) (w : Window) :
    interiorFull (widthAt (kindAt u 6)) (blockAt (kindAt u 6)) w.k w.x w.y w.z w.ty w.tz =
      threeInterior u w :=
  interiorFixed_incoming u w _ fun e l s t => (slicedWord_fixed u w.k e l s t).symm

#print axioms slicedWord_fixed
#print axioms interiorFull_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
