import Uniform2754ChainRadiusProofJointOwnerWidths22
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
set_option exponentiation.threshold 1500000

theorem ownerSum (b A : ℕ) (freq : Code → ℕ) (I : Finset Mask)
    (V : Mask → ℕ) (F : Mask → OwnerFee) :
    (∑ m ∈ I,V m * ownerPrice b A freq (F m)) =
      ownerPrice b A freq (fun p t a D k => ∑ m ∈ I,V m * F m p t a D k) := by
  simp only [ownerPrice,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [←sum_add_distrib,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  ring

def rateMask (V : Mask → ℕ) (D : ℕ) :=
  ∑ m ∈ Paired.Duty.selected 0 false false, V m * dScale D m
def pooledWord (V : Mask → ℕ) (W : FullGrid) (b s A : ℕ) : OwnerFee :=
  fun p t bit D k => if D ≤ 1 then 0 else
    W b s p D (if bit then t else t-1) (A-t-k) * rateMask V D

theorem gridMerge (W : FullGrid) (freq : Code → ℕ) (s : ℕ) (V : Mask → ℕ) :
    (∑ m ∈ Paired.Duty.selected 0 false false,V m * ownedCell W freq m s) =
      let b := mass freq (fun _ => 1)
      let A := mass freq (fun c => c.2.2.2)
      if s+b ≤ 22 then ownerPrice b A freq (pooledWord V W b s A) else 0 := by
  simp only [ownedCell]
  split
  · rename_i h
    try simp only [if_pos h]
    rw [ownerSum _ _ _ _ _ (fun m => gridWord W m _ s _)]
    refine congrArg (ownerPrice _ _ _) ?_
    funext p t bit D k
    simp only [pooledWord,gridWord,rateMask]
    split
    · simp
    rw [mul_sum]
    exact sum_congr rfl fun m _ => mul_left_comm _ _ _
  rename_i h
  simp [h]

def mergedBill (W : FullGrid) (freq : Code → ℕ) (u k : ℕ) (L : Bool → ℕ) :=
  let b := mass freq (fun _ => 1)
  let A := mass freq (fun c => c.2.2.2)
  ∑ s ∈ range (populationSize k L+1), if s+b ≤ 22 then
    ownerPrice b A freq (pooledWord (fun m =>
      unitCoeff u 7 k L ∅ true m s + unitCoeff u 7 k L ∅ false m s) W b s A)
    else 0

theorem mergeAll (W : FullGrid) (freq : Code → ℕ) (u k : ℕ) (L : Bool → ℕ) :
    (∑ m ∈ Paired.Duty.selected 0 false false, ∑ s ∈ range (populationSize k L+1),
      (unitCoeff u 7 k L ∅ true m s + unitCoeff u 7 k L ∅ false m s) * ownedCell W freq m s) =
        mergedBill W freq u k L := by
  rw [sum_comm]
  exact sum_congr rfl fun s _ => gridMerge W freq s _
#print axioms mergeAll
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
