import RetainCommonProof2752
import RetainFactoredProof2752
import RetainWidthProof2752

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
open Sweep
open Bulk.Capped (grid)
open Sources.WalkDots (factored_eq)

def exactScore (S : Thresholds) (t : Fin 28) (i : Fin 3) :=
  RetainPacked2752.Products.commonScore (setup S t i) sixRows (tables (t.val+1))

def exactTarget (t : Fin 28) (i : Fin 3) :=
  RetainPacked2752.Products.multiplier (Event.width i) (t.val+1) 7 * target t i

theorem exactScore_eq (S : Thresholds) (t : Fin 28) (i : Fin 3) :
    exactScore S t i =
      RetainPacked2752.Products.multiplier (Event.width i) (t.val+1) 7 *
        numerator grid gridUnit i (t.val+1) (S i t).1 (S i t).2 0 +
      exactMass grid i (t.val+1) (S i t).1 (S i t).2 7
        (terminal gridUnit i (t.val+1) false) := by
  let q := t.val+1
  let s := config grid i q (S i t).1 (S i t).2
  rw [exactScore, RetainPacked2752.Products.commonScore, factored_eq]
  change RetainPacked2752.Products.multiplier (Event.width i) q 7 *
      RetainPacked2752.initial s (RetainPacked2752.fastPrice s sixRows (tables q) true) +
    RetainBatch2752.value (RetainPacked2752.priceAt
      (RetainPacked2752.fastPrice s sixRows (tables q) false)) (RetainPacked2752.Products.common s 7) = _
  unfold s
  rw [fastPrice_eq, initial_eq]
  <;> rfl

private theorem combine (c n m u t : ℕ) (hc : 0 < c) (h : c*n+m ≤ c*t) :
    (n : ℚ)/u + (m : ℚ)/((c*u : ℕ) : ℚ) ≤ (t : ℚ)/u := by
  have h0 : (c : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hc)
  have eq (k : ℕ) : (k : ℚ)/u = ((c*k : ℕ) : ℚ)/((c*u : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ h0]
  rw [eq n, eq t, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

open RetainRefinedCaps2752 (widthTicks)

theorem exactWidth (S : Thresholds) (t : Fin 28) (i : Fin 3)
    (h : exactScore S t i ≤ exactTarget t i) :
    Walk2752.widthCost S t i ≤ (widthTicks (t.val+1) i : ℚ)/10^9 := by
  let q := t.val+1
  let c := RetainPacked2752.Products.multiplier (Event.width i) q 7
  let N := numerator grid gridUnit i q (S i t).1 (S i t).2 0
  let M := exactMass grid i q (S i t).1 (S i t).2 7 (terminal gridUnit i q false)
  rw [exactScore_eq, exactTarget] at h
  refine (width_forward S t i _ (exactForward grid gridUnit i q _ _ (by unfold q; omega))).trans ?_
  have h0 : divisor gridUnit i q 0 = walkUnit q := by
    unfold divisor walkUnit
    apply congrArg (fun k : ℕ => 2^192 * k)
    rw [deckUnit, if_pos (by rfl)]
  have h7 : populationUnit gridUnit i q 7 = walkUnit q := by
    unfold populationUnit walkUnit
    apply congrArg (fun k : ℕ => 2^192 * k)
    change rollUnit (Event.width i) q (rowUnit gridUnit q) 0 = _
    rw [rollUnit]
  rw [charge, exactTable, h0, h7]
  have hc : 0 < c := multiplier_pos i q 7
  have hp : 0 ≤ Load.commonPrice i t := by unfold Load.commonPrice Load.common; positivity
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (combine c N M (walkUnit q) (target t i) hc h) (Load.capPos i))
    hp) (by norm_num : (0 : ℚ) ≤ 10^6)) ?_
  exact priceTarget i t (target t i) le_rfl

theorem exactJoined (S : Thresholds) (t : Fin 28) (ht : 6 ≤ t.val+1)
    (structural : joined t ≤ ∑ p ∈ range 8, subtotal grid S t p)
    (h : ∀ i, exactScore S t i ≤ exactTarget t i) : joined t ≤ refinedCap t := by
  refine glue S t (widthTicks (t.val+1) 0) (widthTicks (t.val+1) 1)
    (widthTicks (t.val+1) 2) (RetainRefinedCaps2752.ticks (t.val+1))
    (by omega) structural (exactWidth S t 0 (h 0)) (exactWidth S t 1 (h 1))
    (exactWidth S t 2 (h 2)) ?_
  rw [RetainRefinedCaps2752.ticks, if_neg (by omega)]

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
