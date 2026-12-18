import Uniform2754OrdinaryHistoryBucket
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

def timedUnits (a t r : ℕ) (m : Bool) :=
  if 4*a+15 ≤ t then 1
  else if a ≤ 6 then 2*premium r m
  else cohort a t (if r=4 then 4 else 2)

def timedRate (b t : ℕ) : Status → ℚ
  | .pending => 1/2048
  | .centered => siteRate (t-4*b)
  | .released a _ r m => (timedUnits a t r m:ℚ)/2048

theorem timedBound (a b i t r : ℕ) (m : Bool) (hi : i < 4) (hr : r=1 ∨ r=2 ∨ r=4)
    (_ht : 29 ≤ t) :
    ageRate b t (.released a i r m) ≤ timedRate b t (.released a i r m) := by
  rw [timedRate,timedUnits]
  split
  · apply (cohortBound a b t i r m hi (by omega)).trans
    rw [clusterMature (by omega)]
  split
  · exact premiumCap _ _ _ hr
  apply (cohortBound a b t i r m hi (by omega)).trans
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cohortTwo _ _ _ hr)) (by positivity)

variable {X : Type} {p : X → Path} {w : Path} {Z L : Finset X}
  {u n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}

theorem timedStart {b i j z : ℕ} (hu : Width u) (old : Paired.History p key w Z z N v)
    (l : 28 ≤ i) (r : i < 36) (small : j ≤ 8) :
    startCost u b i j v ≤ timedRate b (i+1+j) v := by
  apply (startAge hu l r small v).trans
  cases v with
  | pending | centered => exact le_rfl
  | released a i rad m =>
    obtain ⟨_,_,hi,hr,_⟩ := old.2
    exact timedBound _ _ _ _ _ _ hi hr.1 (by omega)

#print axioms timedBound
#print axioms timedStart
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
