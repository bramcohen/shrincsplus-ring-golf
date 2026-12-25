import Uniform2754LightSlicedGen
import Uniform2752LightSlicedFixedBridge
import Uniform2754LightBroadMatrix

/-! UNTESTED. Bridge from `slicedStage` to `slicedWord 5 u b k e l s i j h t`: `kindAt u b` has value `kindF u b`, and
`widthAt`, `blockAt` are `widthF`, `blockF` of the kind. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open Paired.RapidRank
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

open _root_.Uniform2754.LightSlicedFixed (kindF widthF blockF slicedGen slicedStage)
open _root_.Uniform2754.LightIncomingFixed (unpackAt)

theorem kind_val (u b : ℕ) : (kindAt u b).val = kindF u b := by
  unfold kindAt kindF
  split_ifs <;> rfl

theorem width_val (a : Fin 6) : widthAt a = widthF a.val := rfl

theorem block_val (a : Fin 6) : blockAt a = blockF a.val := rfl

theorem slicedWord_stage (u b k e l s : ℕ) (i j h : Bool) (t : Fin 4) :
    slicedWord 5 u b k e l s i j h t = slicedStage u b i j h k e l s t.val := by
  rw [slicedWord_light]
  unfold _root_.Uniform2754.LightSlicedFixed.slicedStage _root_.Uniform2754.LightSlicedFixed.slicedGen
  rw [width_val, block_val, kind_val]
  split <;> simp only [unpack_fixed]

#print axioms kind_val
#print axioms slicedWord_stage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
