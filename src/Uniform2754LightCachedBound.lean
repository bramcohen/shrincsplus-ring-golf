import Uniform2754LightTopDiv
import Uniform2754ChainRadiusProofJointShiftLightContract

/-! UNTESTED. Bound a cached tariff by applying the grid correction
to each positive price before taking the full hot and cold lane sums. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.WideFinal
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim PhysicalSum.ChainRim.Duty PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

abbrev LaneEstimate := ℕ → ℕ → Bool → ℕ → ℕ → ℚ

def lanePrice (R : ℕ) (v : ℚ) := if 0 < v then v + 1 / R else 0

def laneEstimate (R n : ℕ) (d : Fin 4) (w : Window) (E L b A : ℕ) (v : LaneEstimate) :=
  ∑ p ∈ range (min 25 b+1), ∑ t ∈ admissibleAges b A p,
    ∑ D ∈ range (b-p+1), ∑ k ∈ range (D+1),
      (coldRows n d w E L (p-t) (D-k) : ℚ) *
        ((hotRows n d w E L t k : ℚ) * lanePrice R (v p t false D k) +
          (quietRows n d w E L t k : ℚ) * lanePrice R (v p t true D k))

theorem cached_upper (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r : ℕ)
    (hr : 0 < R) (v : LaneEstimate)
    (hv : ∀ p ≤ min 25 (n-w.k), ∀ t ∈ admissibleAges (n-w.k) w.x p,
      ∀ D ≤ n-w.k-p, ∀ k ≤ D, ∀ bit : Bool,
      (chosenNumerator n d m r (n-w.k) s w.x p t bit D k : ℚ) /
        LatePair.Joint.common (2^500) n ≤ v p t bit D k) :
    (cached R n d w s m r : ℚ) / R ≤ laneEstimate R n d w 0 0 (n-w.k) w.x v := by
  unfold cached splitLanes laneEstimate
  simp only [Nat.cast_sum, Finset.sum_div]
  refine sum_le_sum fun p hp => sum_le_sum fun t ht =>
    sum_le_sum fun D hD => sum_le_sum fun k hk => ?_
  have price (bit : Bool) :
      (chosenFees R n d m r (n-w.k) s w.x p t bit D k : ℚ) / R ≤ lanePrice R (v p t bit D k) :=
    chosenFees_pre R n d m r (n-w.k) s w.x p t bit D k hr _
      (hv p (Nat.le_of_lt_succ (mem_range.mp hp)) t ht
        D (Nat.le_of_lt_succ (mem_range.mp hD)) k (Nat.le_of_lt_succ (mem_range.mp hk)) bit)
  simp only [Nat.cast_mul, Nat.cast_add, mul_div_assoc, add_div]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (price false) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (price true) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)

#print axioms cached_upper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.WideFinal
