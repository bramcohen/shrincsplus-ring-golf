import Uniform2754LightSlotVec
import Uniform2754LightArrivalExpansion

/-! UNTESTED. Identify the computable table directly at every digit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Contacts Paths Paired Paired.Duty.RefinedGate
open Uniform2754.LightSlot
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000

private theorem slotMass_eq (u b q : ℕ) (w : Window) (E L : ℕ) :
    slotMass (q-w.k-w.x-w.y-w.z) w.y w.z w.ty w.tz (num u b) (den u b / 4096) E L =
      integerBlock w u b q E L := by
  simp only [integerBlock, blockProduct, erased, one_pow, one_mul] <;> rfl

private theorem unpack_digit (R z i : ℕ) :
    _root_.Alias29.Radix.unpack R z i = z / R^i % R := by
  induction i generalizing z with
  | zero => simp [_root_.Alias29.Radix.unpack]
  | succ i ih =>
    rw [_root_.Alias29.Radix.unpack, ih, Nat.div_div_eq_div_mul, pow_succ']

theorem slotVec_incomingWord (u b q : ℕ) (w : Window) (n e : ℕ) :
    slotVec q (q-w.k-w.x-w.y-w.z) w.y w.z w.ty w.tz (num u b) (den u b / 4096) n e =
      incomingWord u b q w (e+(q+1)*(n-e)) := by
  rw [incomingWord, unpack_digit]
  simp only [slotVec, slotMass_eq, capCode, capBase]

#print axioms slotVec_incomingWord
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
