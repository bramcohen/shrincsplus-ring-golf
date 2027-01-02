import Uniform2754ChainRadiusProofJointShare
import Uniform2754ChainRadiusProofJointSize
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
open _root_.Uniform2754.Small.Packed
set_option maxRecDepth 32000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1500000

def laneWord (cs : List Group) (age m D : ℕ) :=
  limb (2^128) (jointPack (29-age) (2^128) (cs.map (setLane 1))) (29*D+m)

abbrev OwnerFee := ℕ → ℕ → Bool → ℕ → ℕ → ℕ

def ownerPrice (b A : ℕ) (freq : Code → ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 25 b+1), ∑ t ∈ admissibleAges b A p,
    ∑ D ∈ range (b-p+1), ∑ k ∈ range (D+1),
      let a := laneWord (coldGroups freq) 0 (p-t) (D-k)
      let h := laneWord (hotGroups freq) 1 t k
      let c := laneWord (quietGroups freq) 1 t k
      a*((h-c)*F p t false D k + c*F p t true D k)

theorem ownerPriceBound (b A : ℕ) (freq : Code → ℕ) (F : OwnerFee) (R : ℕ)
    (Y : ℕ → ℕ → Channel) (eq : ∀ p t bit D k, Y p t bit D k = (F p t bit D k : ℚ)/R) :
    max 0 (lookup b A freq Y) ≤ (ownerPrice b A freq F:ℚ)/R := by
  apply max_le (by positivity)
  simp only [lookup,dotCost,ownerPrice,Nat.cast_sum,sum_div]
  refine sum_le_sum fun p _ => sum_le_sum fun t _ =>
    sum_le_sum fun D _ => sum_le_sum fun k _ => ?_
  let a := laneWord (coldGroups freq) 0 (p-t) (D-k)
  let h := laneWord (hotGroups freq) 1 t k
  let c := laneWord (quietGroups freq) 1 t k
  have sub : (h:ℚ)-c ≤ ((h-c:ℕ):ℚ) := by
    by_cases hc : c ≤ h
    · rw [Nat.cast_sub hc]
    exact (sub_nonpos.mpr (Nat.cast_le.mpr (le_of_not_ge hc))).trans (Nat.cast_nonneg _)
  simp only [eq,lots,Bool.false_eq_true,if_false,if_true]
  change (a:ℚ)*((h:ℚ)-c)*_ + (a:ℚ)*c*_ ≤ _
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sub (Nat.cast_nonneg a)) (by positivity)) le_rfl).trans ?_
  simp only [Nat.cast_mul,Nat.cast_add]
  unfold a c h
  apply le_of_eq
  ring

def gridUnit := 1000000*2^320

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

#print axioms ownerPriceBound
#print axioms ownerSum
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
