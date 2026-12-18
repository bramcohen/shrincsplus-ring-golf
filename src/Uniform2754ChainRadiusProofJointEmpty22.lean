import Uniform2754ChainRadiusProofJointJoined22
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
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight
set_option exponentiation.threshold 16384

theorem emptyMenu (n lim : ℕ) (big : Bool) : finalRows n lim ∅ big = oneTicket := by
  simp [finalRows,Wide.History2754.firstLoss,MenuDP.menuSlots,iLayer]

theorem sparseEmpty (B : Region) (D j a r : ℕ) (hD : D ≤ 8) :
    sparseCell 22 D j a r B front22 (fun e i => oneTicket e a i) =
      if B=.short ∧ a=0 ∧ r=0 ∧ j ≤ D then
        raiseTicket 22 D (front22 D j) * raiseTicket 22 0 1 else 0 := by
  simp only [sparseCell,loopEq]
  rw [sum_eq_single_of_mem D (mem_range.mpr (by omega))]
  · by_cases jD : j ≤ D
    · rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
      · by_cases ar : a=0 ∧ r=0
        · rcases ar with ⟨rfl,rfl⟩
          cases B <;> simp [leftWeight,rightWeight,Region.left,Region.right,jD,
            oneTicket,show D≤12 by omega,show ¬12<D by omega,raiseTicket]
        have ne : D-D+a+r ≠ 0 := by omega
        rw [if_neg (show ¬ (B=.short ∧ a=0 ∧ r=0 ∧ j ≤ D) from fun h => ar ⟨h.2.1,h.2.2.1⟩)]
        split
        · rw [oneTicket,if_neg (by omega)]
          simp [raiseTicket]
        rfl
      intro i hi ne
      split
      · have off : ¬ (D-D+a+r=0 ∧ a=0 ∧ j-(i-r)=0) := by omega
        rw [oneTicket,if_neg off]
        simp [raiseTicket]
      rfl
    rw [if_neg (fun h => jD h.2.2.2)]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    split
    · have off : ¬ (D-D+a+r=0 ∧ a=0 ∧ j-(i-r)=0) := by omega
      rw [oneTicket,if_neg off]
      simp [raiseTicket]
    rfl
  intro x hx ne
  refine sum_eq_zero fun i _ => ?_
  split
  · have off : D-x+a+r ≠ 0 := by omega
    rw [oneTicket,if_neg (fun h => off h.1)]
    simp [raiseTicket]
  rfl

theorem noLate22 (lim D j a : ℕ) (hD : D ≤ 8) :
    integerGroup 22 0 8 lim {0} ∅ D j a =
      if a=0 ∧ j ≤ D then raiseTicket 22 D (front22 D j) * raiseTicket 22 0 1 else 0 := by
  rw [groupRead22 _ _ _ _ _ hD]
  simp only [fastGroup22,emptyMenu,sparseEmpty _ _ _ _ _ hD]
  rw [sum_eq_single_of_mem Region.short (by simp)]
  · rw [sum_eq_single_of_mem 0 (by simp)]
    · simp
    intro r _ h; simp [h]
  intro B _ h
  simp [h]

#print axioms noLate22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
