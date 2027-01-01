import RetainWidthSplit2752
import RetainRefinedCapsProof2752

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
open RetainRefinedCaps2752 (widthTicks)

theorem piece_last (S : Thresholds) (t : Fin 28) (i : Fin 3) : piece S t i 7 = 0 := by
  have hf (d : Fin 4) : finalTicket grid gridUnit i (t.val+1) (S i t).1 (S i t).2 d 7 = 0 := by
    rw [finalTicket, if_pos rfl]
    have zero : (∑ l ∈ range (t.val+1+1), (t.val+1).choose l *
        ((Event.width i-1)^(t.val+1-l) * finalRoot gridUnit i (t.val+1) d l)) = 0 := by
      apply sum_eq_zero
      intro l hl
      rw [finalRoot_zero _ _ _ _ _ (by omega) (Nat.le_of_lt_succ (mem_range.mp hl)),mul_zero,mul_zero]
    simp only [zero, Nat.cast_zero, zero_div]
  simp [piece, hf]

theorem piece_eq (S : Thresholds) (t : Fin 28) (i : Fin 3) (p : ℕ) (hp : p < 7) :
    piece S t i p = Load.commonPrice i t * (Load.unitCap i *
      charge grid gridUnit i (t.val+1) (S i t).1 (S i t).2 p) * 10^6 := by
  rw [piece, ← Finset.mul_sum, ticketPositions _ _ _ _ _ _ _ hp]
  <;> rfl

theorem width_forward (S : Thresholds) (t : Fin 28) (i : Fin 3) (A : Table)
    (ok : ForwardBound grid gridUnit i (t.val+1) (S i t).1 (S i t).2 A) :
    Walk2752.widthCost S t i ≤ Load.commonPrice i t * (Load.unitCap i *
      (charge grid gridUnit i (t.val+1) (S i t).1 (S i t).2 0 +
       A 7 (terminal gridUnit i (t.val+1) false))) * 10^6 := by
  have each (p : ℕ) (hp : p ∈ range 7) := piece_eq S t i p (mem_range.mp hp)
  rw [Walk2752.widthCost, sum_range_succ, piece_last, add_zero, sum_congr rfl each,
    ← sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (forwardPrice _ _ _ _ _ _ _ ok) (Load.capPos i))
    (by unfold Load.commonPrice Load.common; positivity)

def score (S : Thresholds) (t : Fin 28) (i : Fin 3) :=
  RetainPacked2752.fastScore (setup S t i) sixRows (tables (t.val+1))

theorem score_eq (S : Thresholds) (t : Fin 28) (i : Fin 3) :
    score S t i = walkMass grid S t i
      (readBatch observe (RetainPacked2752.fastPlan (setup S t i))) := by
  have cfg : setup S t i = config grid i (t.val+1) (S i t).1 (S i t).2 := rfl
  simp only [score, cfg, RetainPacked2752.fastScore, fastPrice_eq, initial_eq]
  <;> rfl

private theorem castTick (a b u : ℕ) (hu : 0 < u)
    (h : a * 10^9 ≤ b * u) : (a : ℚ) / u ≤ (b : ℚ) / 10^9 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  exact_mod_cast h

theorem priceTarget (i : Fin 3) (t : Fin 28) (m : ℕ) (h : m ≤ target t i) :
    Load.commonPrice i t * (Load.unitCap i * ((m : ℚ) / walkUnit (t.val+1))) * 10^6 ≤
      (widthTicks (t.val+1) i : ℚ) / 10^9 := by
  rw [Source2752.widthCost]
  have hd : 0 < widthDen := by unfold widthDen; positivity
  have hu : 0 < walkUnit (t.val+1) := by unfold walkUnit rowUnit gridUnit; positivity
  apply castTick _ _ _ (Nat.mul_pos hd hu)
  refine le_trans ?_ (targetRoom t i)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (widthAtom i * Load.pooled i.val (t.val+1)) h)

theorem width_bound (S : Thresholds) (t : Fin 28) (i : Fin 3)
    (h : score S t i ≤ target t i) :
    Walk2752.widthCost S t i ≤ (widthTicks (t.val+1) i : ℚ) / 10^9 := by
  let q := t.val+1
  let B := readBatch observe (RetainPacked2752.fastPlan (setup S t i))
  have ok := Sweep.forward grid gridUnit i q (S i t).1 (S i t).2 observe
    (RetainPacked2752.fastPlan (setup S t i)) (fastSound grid i q _ _ (by unfold q; omega))
  refine (width_forward S t i _ ok).trans ?_
  rw [massPrice grid S t i B]
  rw [score_eq] at h
  exact priceTarget i t (walkMass grid S t i B) h

theorem refinedJoined (S : Thresholds) (t : Fin 28) (ht : 6 ≤ t.val+1)
    (structural : joined t ≤ ∑ p ∈ range 8, subtotal grid S t p)
    (h : ∀ i, score S t i ≤ target t i) : joined t ≤ refinedCap t := by
  refine glue S t (widthTicks (t.val+1) 0) (widthTicks (t.val+1) 1)
    (widthTicks (t.val+1) 2) (RetainRefinedCaps2752.ticks (t.val+1))
    (by omega) structural (width_bound S t 0 (h 0)) (width_bound S t 1 (h 1))
    (width_bound S t 2 (h 2)) ?_
  rw [RetainRefinedCaps2752.ticks, if_neg (by omega)]

theorem refinedLow (t : Fin 28) (ht : 6 ≤ t.val+1) (hi : t.val ≤ 18)
    (h : ∀ i, score (settingsAt t) t i ≤ target t i) : joined t ≤ refinedCap t :=
  refinedJoined _ t ht (joined_eq_sum t (by omega) hi).le h

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
