import Uniform2754ChainRadiusProofPair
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

namespace PairMenu
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

abbrev Blocks := List Assignment.Block
def occupancy (cs : Blocks) := (cs.map Assignment.Block.n).sum
def ages (cs : Blocks) := (cs.map fun c => c.n * c.recent).sum
def factor (cs : Blocks) := (cs.map fun c => c.u ^ c.n).prod

theorem noRoom (cs : Blocks) (F : ℕ → ℕ → ℚ)
    (off : ∀ i ≤ occupancy cs, ∀ j, F i j = 0) : Assignment.aggregate cs F = 0 := by
  induction cs generalizing F with
  | nil => exact off 0 (Nat.zero_le _) 0
  | cons c cs ih =>
    rw [Assignment.aggregate,Assignment.category]
    apply sum_eq_zero
    intro i hi
    have ok := Nat.le_of_lt_succ (mem_range.mp hi)
    have e : Assignment.aggregate cs (fun k l => F (i+k) (i*c.recent+l)) = 0 :=
      ih _ (fun k hk l => off _ (by simpa [occupancy] using Nat.add_le_add ok hk) _)
    rw [e,mul_zero,mul_zero]

theorem exactFull (cs : Blocks) (F : ℕ → ℕ → ℚ)
    (off : ∀ i < occupancy cs, ∀ j, F i j = 0) :
    Assignment.aggregate cs F = factor cs * F (occupancy cs) (ages cs) := by
  induction cs generalizing F with
  | nil => simp [Assignment.aggregate,factor,occupancy,ages]
  | cons c cs ih =>
    rw [Assignment.aggregate,Assignment.category,sum_eq_single_of_mem c.n
      (mem_range.mpr (Nat.lt_succ_self _))]
    · rw [ih _ (fun k hk l => off _ (by simpa [occupancy] using Nat.add_lt_add_left hk c.n) _)]
      simp [Nat.choose_self,factor,occupancy,ages,mul_assoc]
    intro i hi ne
    have ok := lt_of_le_of_ne (Nat.le_of_lt_succ (mem_range.mp hi)) ne
    have e : Assignment.aggregate cs (fun k l => F (i+k) (i*c.recent+l)) = 0 :=
      noRoom _ _ (fun k hk l => off _ (by simpa [occupancy] using Nat.add_lt_add_of_lt_of_le ok hk) _)
    rw [e,mul_zero,mul_zero]

def unitPair (c dark recent : ℕ) (fees : List (Bool → ℚ)) :=
  ∑ h ∈ range 3, Assignment.coeff (fees.map (padded (earlyK 3 2 0))) h *
      (2 * Assignment.dot 0 (duplex [] 0) (Signed.mix (sleepers (dark-2) recent)
        (ChainRim.price c)) h)

theorem factorPair (c : Context) (h : occupancy c.blocks = 2) (fees : List (Bool → ℚ)) :
    two c fees = factor c.blocks * unitPair c.active c.dark (c.recent-ages c.blocks) fees := by
  unfold two rowEval unitPair
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [exactFull c.blocks _ (by intro a ha k; rw [h] at ha; exact if_neg (by omega))]
  simp [h,Nat.factorial]
  ring

#print axioms factorPair
end PairMenu
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
