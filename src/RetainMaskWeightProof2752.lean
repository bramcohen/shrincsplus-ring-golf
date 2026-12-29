import RetainPackedRankBridge2752
import RetainMaskWeight2752
import RetainEnd2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open RetainPacked2752 (dueWord pop digitAt maskDigit maskWeight)

theorem due_eq : ∀ (inc : Bool) (d : Fin 4) (m : Fin 16),
    fromBits (RetainPacked2752.bits (dueWord inc d m.val)) = Partial.due inc d (LightMaskList.maskOf m.val) := by
  decide +kernel

theorem card_eq : ∀ (inc : Bool) (d : Fin 4) (m : Fin 16),
    pop (dueWord inc d m.val) = (Partial.due inc d (LightMaskList.maskOf m.val)).card := by
  decide +kernel

theorem digit_eq (f : ℕ → ℕ) (s : ℕ) :
    digitAt f s = _root_.Alias29.Radix.unpack (f 1+1) (f (f 1+1)) s := by
  have h (R z r : ℕ) : z / R^r % R = _root_.Alias29.Radix.unpack R z r := by
    induction r generalizing z with
    | zero => simp [_root_.Alias29.Radix.unpack]
    | succ r ih =>
      rw [_root_.Alias29.Radix.unpack, ← ih (z / R), Nat.div_div_eq_div_mul, pow_succ']
  exact h _ _ _

theorem maskDigit_eq (u k E L l m : ℕ) (v : Bool) (s : ℕ) :
    maskDigit u k E L l m v s =
      if E+L ≤ 5 then unitCoeff u 7 k (fun a => if a then L else E)
        (fromBits (RetainPacked2752.bits l)) v (LightMaskList.maskOf m) s
      else fullCoeff u 7 k (fun a => if a then L else E) (fromBits (RetainPacked2752.bits l)) v s := by
  have free (n : Bool → ℕ) (R : ℕ) :
      _root_.Alias29.PairLite.freeAt u 7 k n v R (RetainPacked2752.bits l) =
        freeCode u 7 k n (fromBits (RetainPacked2752.bits l)) v R := by
    simpa only [fromBits, Equiv.apply_symm_apply] using
      freeAtEq u 7 k n v R (fromBits (RetainPacked2752.bits l))
  simp only [maskDigit, digit_eq, directCode_bits, free, unitCoeff, fullCoeff]
  <;> rfl

theorem weight_eq (u q k E L s : ℕ) (inc : Bool) (d : Fin 4) (m : Fin 16) :
    maskWeight u q k E L (dueWord inc d m.val) m.val s =
      WideFinal.weight 5 u k (fun a => if a then L else E) q (q-(k+E+L)) (E+L) s
        (Partial.due inc d (LightMaskList.maskOf m.val)) (LightMaskList.maskOf m.val) := by
  by_cases h : E+L ≤ 5
  · simp only [maskWeight, maskDigit_eq, due_eq, card_eq, WideFinal.weight, if_pos h,
      eligibleWeight, basisWeight, Finset.card_pos]
  · simp only [maskWeight, maskDigit_eq, due_eq, card_eq, WideFinal.weight, if_neg h,
      Finset.card_pos]

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
