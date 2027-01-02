import Uniform2754ChainRadiusProofJointLaneCoreGeneric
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
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Bands.Cohorts.ChainRim Bands.Cohorts.ChainRim.Adjusted.Tight

def liftRow (c : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
 | 0, j => f j
 | n+1, j => 2048 * liftRow c f n j + c * liftRow c f n (j+1)

theorem underEight (f : ℕ → ℕ) (r δ j : ℕ) :
    sleepy f (r+δ) r j = liftRow 1 (fun i => sleepy f r r i) δ j := by
  induction r generalizing j with
  | zero =>
    simp only [Nat.zero_add]
    induction δ generalizing j with
    | zero => rw [liftRow]
    | succ δ ih =>
      rw [sleepy,liftRow,ih,ih]
      rfl
  | succ r ih =>
    have aux (δ j : ℕ) : liftRow 1 (fun i => sleepy f (r+1) (r+1) i) δ j =
        2048 * liftRow 1 (fun i => sleepy f r r i) δ j +
          8 * liftRow 1 (fun i => sleepy f r r i) δ (j+1) := by
      induction δ generalizing j with
      | zero => simp only [liftRow,sleepy,Nat.succ_sub_one,Nat.succ_ne_zero,if_false]
      | succ δ hh =>
        rw [liftRow,hh,hh]
        simp only [liftRow]
        ring
    rw [Nat.succ_add,sleepy,Nat.succ_sub_one,if_neg (Nat.succ_ne_zero _),ih,ih,aux]

theorem overEight (f : ℕ → ℕ) (r δ t j : ℕ) :
    sleepy f (r+δ+t) (r+t) j =
      liftRow 8 (liftRow 1 (fun i => sleepy f r r i) δ) t j := by
  induction t generalizing j with
  | zero => rw [liftRow,Nat.add_zero,Nat.add_zero]; exact underEight f r δ j
  | succ t ih =>
    rw [Nat.add_succ,Nat.add_succ,sleepy,Nat.succ_sub_one,if_neg (Nat.succ_ne_zero _),ih,ih,liftRow]

theorem liftMul (f : ℕ → ℕ) (c a t j : ℕ) :
    liftRow c (fun i => a * f i) t j = a * liftRow c f t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [liftRow,ih,ih,liftRow];ring

theorem liftSum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℕ) (c t j : ℕ) :
    liftRow c (fun i => ∑ x ∈ s,f x i) t j = ∑ x ∈ s,liftRow c (f x) t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [liftRow,ih,ih,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [liftRow]

def repeatedMix (live p : ℕ) (v : Mask) (unit j : ℕ) :=
  ∑ u ∈ range (live+1), (finalCost HistU16B8N1.catalogue 8 unit live p 0 u
      (Bands.Cohorts.ChainRim.maskSlot v) * 2048^u) * sleepy (bare u) (live-u) (live-u) j

theorem factorLane {n live δ h t u : ℕ} (eq : live+δ+t+h=n) (hu : u ≤ live) (j : ℕ) :
    laneCore n δ h u j =
      2048^(3*n) * (2048^u * liftRow 8
        (liftRow 1 (fun i => sleepy (bare u) (live-u) (live-u) i) δ) t j) := by
  rw [←overEight]
  rw [show live-u+δ+t=n-u-h by omega,show live-u+t=n-u-h-δ by omega]
  unfold laneCore
  split
  · rename_i hi
    rw [whenHigh hi]
    split
    · rw [←mul_assoc,←pow_add,mul_left_comm,←pow_add,show 3*n+u+(n-u-h)=4*n-h by omega]
    simp
  rw [pow_add];ring

theorem sharedMix {n live δ h t : ℕ} (eq : live+δ+t+h=n) (p : ℕ) (v : Mask)
    (unit j : ℕ) :
    mixCore n live p δ h v unit j =
      2048^(3*n) * liftRow 8 (liftRow 1 (repeatedMix live p v unit) δ) t j := by
  have h1 : liftRow 1 (repeatedMix live p v unit) δ =
      fun j => ∑ u ∈ range (live+1),
        liftRow 1 (fun i => (finalCost HistU16B8N1.catalogue 8 unit live p 0 u
          (Bands.Cohorts.ChainRim.maskSlot v) * 2048^u) * sleepy (bare u) (live-u) (live-u) i) δ j := by
    funext i
    exact liftSum _ _ _ _ _
  rw [mixCore,h1,liftSum,mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [factorLane eq (Nat.le_of_lt_succ (mem_range.mp hu))]
  have pull (a : ℕ) (f : ℕ → ℕ) : liftRow 1 (fun i => a * f i) δ =
      fun i => a * liftRow 1 f δ i := by funext i;exact liftMul .. 
  rw [pull _ (fun i => sleepy (bare u) (live-u) (live-u) i),liftMul _ _ _ t j]
  ring
#print axioms sharedMix
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
