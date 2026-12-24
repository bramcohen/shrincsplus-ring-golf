import Uniform2754LightIncomingGen
import Uniform2754LightIncomingFixedBridge

/-! UNTESTED. Bridge from `incomingGen` to `incomingWord u b 3 w` for every stage `b`: `rateUnit_gen` and `num_gen`
give the rate multiplier and spare count, `integerBlock_gen` identifies the capacity block with `blockGen`, and
`incoming_gen` the incoming word with `incomingGen`. At `b = 6` this is the earlier `incoming_six` with the factor
`1` made explicit. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

open _root_.Uniform2754.LightIncomingFixed
  (enterF paletteF eraseF trimF partGen blockGen capBaseGen capCodeGen incomingGen numFixed unpackAt)
open _root_.Uniform2754.LightPriceDigits (denFixed)

theorem rateUnit_gen (u b : ℕ) (d : Bool) (a t : ℕ) :
    rateUnit u b d a t = enterF a (if d then 2 else 0) t * (denFixed u b / 4096) := by
  unfold rateUnit
  simp [enter, enterF, denFixed, den]

theorem num_gen (u b : ℕ) : num u b = numFixed u b := rfl

theorem integerBlock_gen (w : Window) (u b q E L : ℕ) :
    Paired.Duty.RefinedGate.integerBlock w u b q E L =
      blockGen (denFixed u b / 4096) (numFixed u b) w.k w.x w.y w.z w.ty w.tz q E L := by
  unfold Paired.Duty.RefinedGate.integerBlock blockGen blockProduct
  simp only [rateUnit_gen, num_gen, Paired.Duty.RefinedGate.trim, _root_.Uniform2754.LightIncomingFixed.trimF,
    palette, paletteF, Paired.Duty.erased, Paired.Duty.eraseThree, eraseF, partGen, Nat.add_assoc,
    Nat.mul_assoc]
  simp

theorem incoming_gen (u b : ℕ) (w : Window) (r : ℕ) :
    incomingWord u b 3 w r = incomingGen u b w.k w.x w.y w.z w.ty w.tz r := by
  unfold incomingWord incomingGen
  rw [unpack_fixed]
  unfold Paired.Duty.RefinedGate.capBase Paired.Duty.RefinedGate.capCode capBaseGen capCodeGen
  simp only [integerBlock_gen]

#print axioms integerBlock_gen
#print axioms incoming_gen
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
