import Uniform2754ChainRadiusProofCDF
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

namespace RankPacking
open _root_.Alias29.Radix
theorem below_le (a : Target) (x : Masks.Mask) (z : Run) :
    below a x z ≤ Fintype.card Target := by
  unfold below
  calc
    _ ≤ ∑ _i : Target, (1:ℕ) := sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp

def copyBound (v : Status) (A : Prop) [Decidable A] :=
  ∑ z ∈ (Paired.menu v 0 8).toFinset, if A ∧ z=.dark then 0 else copies v z

theorem centered : copyBound .centered False = 65536 := by decide +kernel
theorem pending : copyBound .pending True ≤ 256 := by decide +kernel

theorem pairBound (v : Status) (u : ℕ) (A D : Prop) [Decidable A] (a : Target) (x : Masks.Mask) :
    polynomial 1 (rawPair v u A D a x) ≤ copyBound v A * Fintype.card Target := by
  have same : Paired.menu v u 8 = Paired.menu v 0 8 := by simp [Paired.menu,Reentry.starts]
  simp only [polynomial,rawPair,copyBound,same,mul_one,←sum_add_distrib,sum_mul]
  apply sum_le_sum
  intro z _
  have eq : (if Cohorts.still v z then 0 else atomPrice v A D a x z) +
      (if Cohorts.still v z then atomPrice v A D a x z else 0) = atomPrice v A D a x z := by
    split <;> simp
  rw [eq,atomPrice]
  split
  · rename_i h
    have ok : ¬ (A ∧ z=.dark) := fun ab => (h.1.mpr ab.1).2 ab.2
    rw [if_neg ok]
    exact Nat.mul_le_mul_left _ (below_le ..)
  · exact Nat.zero_le _

theorem batchBound (u k total young : ℕ) (x : Masks.Mask) :
    batch u k total young 1 x ≤
    Fintype.card Target * (65536 * Fintype.card Target)^k *
      (256 * Fintype.card Target)^(total-young+young) := by
  rw [mul_assoc,pow_add,←mul_assoc (((65536:ℕ)*Fintype.card Target)^k)]
  nth_rw 1 [←card_univ (α:=Target)]
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro a _
  apply Nat.mul_le_mul
  · apply Nat.mul_le_mul
    · apply Nat.pow_le_pow_left
      exact (pairBound ..).trans (Nat.mul_le_mul_right _ centered.le)
    · apply Nat.pow_le_pow_left
      exact (pairBound ..).trans (Nat.mul_le_mul_right _ pending)
  · apply Nat.pow_le_pow_left
    exact (pairBound ..).trans (Nat.mul_le_mul_right _ pending)

#print axioms batchBound
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
