import SourceWalkExact2752
import RetainPlanProof2752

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
open Bulk.Capped (grid)
namespace FixedUnit
open RetainRefinedCaps2752 (widthTicks)

/-! SourceLean2752.md, Exact forward recurrence with the first unit throughout. -/
theorem positive_unit (i : Fin 3) (q : ℕ) : 0 < populationUnit gridUnit i q 1 := by
  have back (b : ℕ) (hi : b ≤ 6) (h : 0 < populationUnit gridUnit i q (b+1)) :
      0 < populationUnit gridUnit i q b := by
    rw [populationUnit_step _ _ _ b hi]
    exact Nat.mul_pos (Sweep.unit_pos i q b) h
  apply back 1 (by decide)
  apply back 2 (by decide)
  apply back 3 (by decide)
  apply back 4 (by decide)
  apply back 5 (by decide)
  apply back 6 (by decide)
  change 0 < 2^192 * rowUnit gridUnit q
  unfold rowUnit gridUnit
  positivity

def Budget (t : Fin 28) (i : Fin 3) (z : ℕ) : Prop :=
  widthTotal t i z * 10^9 ≤ widthTicks (t.val+1) i *
    (widthDen * populationUnit gridUnit i (t.val+1) 1)

theorem receipt (S : Thresholds) (t : Fin 28) (i : Fin 3) (z : ℕ)
    (bound : total i (t.val+1) (S i t).1 (S i t).2 ≤ z)
    (pay : Budget t i z) :
    Walk2752.widthCost S t i ≤ (widthTicks (t.val+1) i : ℚ) / 10^9 := by
  have hp := positive_unit i (t.val+1)
  have hd : 0 < widthDen := by unfold widthDen; positivity
  refine (Terminal.width_forward S t i _ (forward i _ _ _ hp)).trans ?_
  rw [total_eq _ _ _ _ hp, Source2752.widthCost]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  unfold Budget widthTotal at pay
  have hz := le_trans (Nat.mul_le_mul_right (10^9)
    (Nat.mul_le_mul_left (widthAtom i * Load.pooled i.val (t.val+1)) bound)) pay
  unfold widthTotal
  exact_mod_cast hz

theorem receipts (z : Fin 28 → Fin 3 → ℕ)
    (bound : ∀ t : Fin 28, 6 ≤ t.val+1 → ∀ i,
      total i (t.val+1) (sourceCuts t i t).1 (sourceCuts t i t).2 ≤ z t i)
    (pay : ∀ t : Fin 28, 6 ≤ t.val+1 → ∀ i, Budget t i (z t i)) :
    WidthRows :=
  fun t ht i => receipt (sourceCuts t) t i (z t i) (bound t ht i) (pay t ht i)

#print axioms positive_unit
#print axioms receipt
#print axioms receipts
end FixedUnit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
