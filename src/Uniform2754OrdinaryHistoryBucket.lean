import Uniform2754OrdinaryHistoryCluster
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

def bucketUnits (a t r : ℕ) (m : Bool) :=
  if a ≤ 3 then 1
  else if a ≤ 6 then 2*premium r m
  else cohort a t (if r=4 then 4 else 2)

def bucketRate (b t : ℕ) : Status → ℚ
  | .pending => 1/2048
  | .centered => siteRate (t-4*b)
  | .released a _ r m => (bucketUnits a t r m:ℚ)/2048

theorem firstCap (r n : ℕ) (h : r=1 ∨ r=2 ∨ r=4) :
    firstCharge r n n ≤ 2*r := by
  unfold firstCharge
  split
  · exact Nat.zero_le _
  apply le_trans (b:=2^(11-minimumAge r)) (Nat.pow_le_pow_right (by decide) (by omega))
  rcases h with rfl|rfl|rfl <;> decide

theorem premiumCap (r n : ℕ) (m : Bool) (h : r=1 ∨ r=2 ∨ r=4) :
    (firstCharge r n n:ℚ)/2048/prepaid r m ≤ ((2*premium r m:ℕ):ℚ)/2048 := by
  have e := firstCap _ n h
  have p : (0:ℚ) < prepaid r m := by
    apply Nat.cast_pos.mpr
    unfold prepaid
    split <;> omega
  rw [div_le_iff₀ p,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_cast
  unfold premium prepaid
  cases m <;> simpa using e

theorem cohortTwo (a t r : ℕ) (h : r=1 ∨ r=2 ∨ r=4) :
    cohort a t r ≤ cohort a t (if r=4 then 4 else 2) := by
  rcases h with rfl|rfl|rfl
  · change cohort a t 1 ≤ cohort a t 2
    unfold cohort firstCharge
    have u : minimumAge 2 ≤ minimumAge 1 := by decide
    split_ifs <;> first | exact Nat.zero_le _ | omega |
      exact Nat.pow_le_pow_right (by decide) (by omega)
  · rfl
  · rfl

theorem bucketBound (a b i t r : ℕ) (m : Bool) (hi : i < 4) (hr : r=1 ∨ r=2 ∨ r=4)
    (ht : 29 ≤ t) :
    ageRate b t (.released a i r m) ≤ bucketRate b t (.released a i r m) := by
  rw [bucketRate,bucketUnits]
  split
  · apply (cohortBound a b t i r m hi (by omega)).trans
    rw [clusterMature (by omega)]
  split
  · exact premiumCap _ _ _ hr
  apply (cohortBound a b t i r m hi (by omega)).trans
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cohortTwo _ _ _ hr)) (by positivity)

variable {X : Type} {p : X → Path} {w : Path} {Z L : Finset X}
  {u n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}

theorem bucketStart {b i j z : ℕ} (hu : Width u) (old : Paired.History p key w Z z N v)
    (l : 28 ≤ i) (r : i < 36) (small : j ≤ 8) :
    startCost u b i j v ≤ bucketRate b (i+1+j) v := by
  apply (startAge hu l r small v).trans
  cases v with
  | pending | centered => exact le_rfl
  | released a i rad m =>
    obtain ⟨_,_,hi,hr,_⟩ := old.2
    exact bucketBound _ _ _ _ _ _ hi hr.1 (by omega)

#print axioms bucketBound
#print axioms bucketStart
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
