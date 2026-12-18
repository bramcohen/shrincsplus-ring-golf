import Uniform2754ChainLateProofHeadBits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}
open Reentry.Paired Reentry.Paired.Forest Paths
variable {B : Type} [Fintype B] [DecidableEq B]

/-- trafficHistogram without the census step: the same bound holds for jointBill itself. -/
theorem jointTraffic (k : Fin 3) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ endSet k x y j p,
      trafficCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i)))) :
    jointBill k n j p ≤ Load.unitCap k * avg (fun x => wordSum k n j x (code x) (P x)) := by
  unfold jointBill
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  rw [← groupedWords]
  apply avgMono
  intro y
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (supportByLabel k x y j p)
    (fun _ _ _ => nn x _))
  exact sum_le_sum fun r h => (trafficStep h).1.trans (upper x y r h)

theorem jointMultiset (k : Fin 3) (p : Profile)
    (code : Ticket → Ticket → ℕ → B) (P : Ticket → (B → ℕ) → ℚ)
    (nn : ∀ x h, 0 ≤ P x h)
    (upper : ∀ x (y : Bucket n), ∀ r ∈ endSet k x y j p,
      trafficCost k x y j p r ≤ P x (freq (fun i => code x (y i) (r i))))
    (rate : Ticket → B → ℚ)
    (up : ∀ x v, avg (wordMultiplicity k x j (code x) v) ≤ rate x v) :
    jointBill k n j p ≤ Load.unitCap k * avg (fun x =>
      ∑ h ∈ bins n B, P x h * multinomialWeight n h (rate x)) := by
  refine le_trans (jointTraffic k p code P nn upper) ?_
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply avgMono
  intro x
  apply sum_le_sum
  intro h m
  apply countPrice n h m _ (nn x h) _ _ _ (up x)
  intro v
  exact div_nonneg (sum_nonneg (fun y _ => Nat.cast_nonneg _)) (Nat.cast_nonneg _)

set_option maxRecDepth 12000
local instance projectedFullTraceEq : DecidableEq TraceLabel := Classical.typeDecidableEq _

/-- groupedCensus for jointBill: no unknown majorant or rate hypothesis remains. -/
theorem jointGrouped (k : Fin 3) (p : Profile) :
    jointBill k n j p ≤ Load.unitCap k * avg (fun x =>
      ∑ h ∈ bins n (Label k j), groupPrice n p h * multinomialWeight n h (labelRate k j x)) := by
  apply jointMultiset k p (labelCode k j) (fun _ => groupPrice n p)
  · intro x h
    unfold groupPrice
    split
    · exact le_max_left _ _
    · exact le_rfl
  · exact fun _ _ _ m => labelPrice m
  · exact fun _ _ => le_rfl

#print axioms jointGrouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
local instance projectedLateTraceEq : DecidableEq LateCount.Full.TraceLabel := Classical.typeDecidableEq _

theorem jointByLabel (j : Fin 44) (k : Fin 3) (i : Fin 28) (p : LateCount.Full.Profile) :
    LateCount.Full.jointBill k (i.val+1) j.val p ≤ countPriceByLabel j k i p :=
  LateCount.Full.jointGrouped k p

theorem totalMono {S : Finset LateCount.Full.Profile} {m m' : LateCount.Full.Profile → ℚ}
    (le : ∀ p ∈ S, m p ≤ m' p) (k : Fin 3) (n j d : ℕ) :
    LateCount.Full.total S m k n j d ≤ LateCount.Full.total S m' k n j d := by
  unfold LateCount.Full.total
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (le p hp)
    (mul_nonneg (by norm_num) (p.quoteNN ..))

theorem projectedMono (n j h : ℕ) (c : Fin 9) {M M' : ℕ → ℚ} (le : ∀ d, M d ≤ M' d) :
    LateCount.projectedBill n j h c M ≤ LateCount.projectedBill n j h c M' := by
  unfold LateCount.projectedBill
  apply mul_le_mul_of_nonneg_right _ (by unfold LateCount.leafFactor; positivity)
  exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (le _) (Nat.cast_nonneg _)

/-- profileBill only needs upper bounds for its mass on the profile grid. -/
theorem profileMono (j : Fin 44) (k : Fin 3) (i : Fin 28) {m m' : LateCount.Full.Profile → ℚ}
    (le : ∀ p ∈ LateCount.Full.grid (i.val+1), m p ≤ m' p) :
    profileBill j k i m ≤ profileBill j k i m' := by
  unfold profileBill
  refine sum_le_sum fun c _ => ?_
  by_cases h : ordered j c
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h]
  exact mul_le_mul_of_nonneg_left (projectedMono _ _ _ _ fun d => totalMono le _ _ _ _)
    (by unfold scale Load.commonPrice Load.common; positivity)

#print axioms jointByLabel
#print axioms profileMono
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
