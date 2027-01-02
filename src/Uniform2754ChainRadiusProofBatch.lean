import Uniform2754ChainRadiusProofPair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}
open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r
namespace PairMenu
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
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
end

def quote (j : ℕ) : ℕ := if j=0 then 993221953221416341907410248186450511 else 4424134729529040472047717103536793710878

def fee (j : ℕ) :=
  unitPair j (3-j) (1-j) (input 0 false [254,254] []) / 2 +
  unitPair j (3-j) (1-j) (input 0 true [254] [])

theorem tight (j : ℕ) (low : j ≤ 1) :
    (quote j:ℚ) - 1 < fee j * 2^158 ∧ fee j * 2^158 ≤ (quote j:ℚ) := by
  interval_cases j <;> decide +kernel

theorem billPair (c : Context) (com : c.common = 2) (load : c.load = 3)
    (size : occupancy c.blocks = 2) (dark : c.dark = 3-c.active)
    (res : c.recent-ages c.blocks = 1-c.active) :
    PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0) =
      factor c.blocks * fee c.active := by
  rw [compact_eq c com load,compact, factorPair c size,factorPair c size,dark,res,fee]
  ring

theorem pricePair (c : Context) (com : c.common = 2) (load : c.load = 3)
    (size : occupancy c.blocks = 2) (dark : c.dark = 3-c.active)
    (res : c.recent-ages c.blocks = 1-c.active) (low : c.active ≤ 1)
    (weight : ℕ) (hw : factor c.blocks * 2^22 = (weight:ℚ)) :
    max 0 (PackedRow.run c 3 1 0 (fun _ => 0) 0 {0} ∅ (program 3 0)) * 2^180 ≤
      ((weight * quote c.active:ℕ):ℚ) := by
  rw [billPair c com load size dark res,max_mul_of_nonneg _ _ (by positivity),zero_mul,Nat.cast_mul]
  apply max_le (by positivity)
  have h := mul_le_mul_of_nonneg_left (tight _ low).2 (Nat.cast_nonneg (α:=ℚ) weight)
  rw [←hw] at h
  rw [←hw]
  exact le_trans (by apply le_of_eq; ring) h

#print axioms pricePair
end PairMenu
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
