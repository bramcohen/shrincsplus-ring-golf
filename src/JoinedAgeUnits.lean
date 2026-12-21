import Uniform2754ChainRadiusProofJointShiftDeck
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint

set_option exponentiation.threshold 1500000

open Paired.Duty.Numeric

/-- Scale of an integer fee on the 2⁻¹⁹² grid after m transitions. -/
def feeScale (i : Fin 3) (q m : ℕ) :=
  rollUnit (Event.width i) q (rowUnit (1000000 * 2^128) q) m

theorem feeScale_step (i : Fin 3) (q m : ℕ) :
    feeScale i q (m+1) =
      (den (Event.width i) (7-(m+1)) ^ q * 8 * (16*radix (7-(m+1)))^(q+1)) *
        feeScale i q m := by
  simp only [feeScale, rollUnit, advanceUnit, Paired.Duty.Numeric.scale, mul_assoc]

theorem rollUnit_scale (i : Fin 3) (q m : ℕ) :
    rollUnit (Event.width i) q (rowUnit (1000000 * 2^320) q) m =
      feeScale i q m * 2^192 := by
  induction m with
  | zero =>
    have h : (1000000:ℕ) * 2^320 = 1000000 * 2^128 * 2^192 := by decide
    simp only [feeScale, rollUnit, rowUnit, h, mul_assoc]
  | succ m ih =>
    rw [rollUnit, ih, feeScale_step]
    simp only [advanceUnit, Paired.Duty.Numeric.scale, mul_assoc]

theorem deckUnit_scale (i : Fin 3) (q : ℕ) (b : Fin 11) (hb : b.val ≤ 7) :
    deckUnit (1000000 * 2^320) i q b = feeScale i q (7-b.val) * 2^192 := by
  rw [← rollUnit_scale]
  unfold deckUnit
  split
  · rename_i h
    rw [h, Nat.sub_self, rollUnit]
  · have h : 7-b.val = 7-(b.val+1)+1 := by omega
    conv_rhs => rw [h, rollUnit]
    rw [show 7-(7-(b.val+1)+1) = b.val by omega]

#print axioms feeScale_step
#print axioms deckUnit_scale
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
