import Uniform2754LightIncomingFixed
import Uniform2752LightInteriorFixedBridge

/-! UNTESTED. Bridge from `LightIncomingFixed` to `incomingWord u 6 3 w`: at `b = 6` the unit rates and
the spare unit are width-free (`rateUnit_six`, `num_six`), so `integerBlock_six` identifies the capacity
block with `blockFixed`, `incoming_six` gives `incomingWord u 6 3 w = incomingFixed ..`, and
`interiorFixed_incoming` restates `interiorFixed_eq` with the Init-only incoming word. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

open _root_.Uniform2754.LightIncomingFixed
  (enterF paletteF eraseF trimF partF blockFixed capBaseFixed capCodeFixed unpackAt incomingFixed)

theorem rateUnit_six (u : ℕ) (d : Bool) (a t : ℕ) : rateUnit u 6 d a t = enterF a (if d then 2 else 0) t := by
  unfold rateUnit
  rw [den_six]
  simp [enter, enterF]

theorem num_six (u : ℕ) : num u 6 = 1 := by
  unfold num
  simp

theorem integerBlock_six (w : Window) (u q E L : ℕ) :
    Paired.Duty.RefinedGate.integerBlock w u 6 q E L =
      blockFixed w.k w.x w.y w.z w.ty w.tz q E L := by
  unfold Paired.Duty.RefinedGate.integerBlock blockFixed blockProduct
  simp only [rateUnit_six, num_six, Paired.Duty.RefinedGate.trim, trimF, palette, paletteF,
    Paired.Duty.erased, Paired.Duty.eraseThree, eraseF, partF, Nat.add_assoc]
  simp

theorem unpack_fixed (R z n : ℕ) : _root_.Alias29.Radix.unpack R z n = unpackAt R z n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => exact ih (z / R)

theorem capBase_six (w : Window) (u : ℕ) :
    Paired.Duty.RefinedGate.capBase w u 6 3 = capBaseFixed w.k w.x w.y w.z w.ty w.tz 3 := by
  unfold Paired.Duty.RefinedGate.capBase capBaseFixed
  rw [integerBlock_six]

theorem capCode_six (w : Window) (u : ℕ) :
    Paired.Duty.RefinedGate.capCode w u 6 3 = capCodeFixed w.k w.x w.y w.z w.ty w.tz 3 := by
  unfold Paired.Duty.RefinedGate.capCode capCodeFixed
  simp only [integerBlock_six, capBase_six]

theorem incoming_six (u : ℕ) (w : Window) (r : ℕ) :
    incomingWord u 6 3 w r = incomingFixed w.k w.x w.y w.z w.ty w.tz r := by
  unfold incomingWord incomingFixed
  rw [unpack_fixed, capBase_six, capCode_six]

theorem interiorFixed_incoming (u : ℕ) (w : Window) (sl : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hsl : ∀ e l s (t : Fin 4), sl e l s t.val = slicedWord 5 u 6 w.k e l s false false false t) :
    _root_.Uniform2754.LightInteriorFixed.interiorFixed
      (incomingFixed w.k w.x w.y w.z w.ty w.tz) sl w.k w.x = threeInterior u w :=
  interiorFixed_eq u w _ sl (funext fun r => (incoming_six u w r).symm) hsl

#print axioms integerBlock_six
#print axioms capBase_six
#print axioms capCode_six
#print axioms incoming_six
#print axioms interiorFixed_incoming
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
