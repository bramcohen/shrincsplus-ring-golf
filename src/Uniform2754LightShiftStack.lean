import Uniform2754ChainWarmProofTraceLagHornerMenuStack
import Uniform2754ChainRadiusProofJointShiftLightDueWords

/-! UNTESTED. A singleton uses a one-element stack at the selected
limit. Every other case uses the ordinary list of slots at full load. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

namespace MenuDP.BatchMenu.Scalar.Direct.General

open Shift

def shiftOffer (q : ℕ) (big : Bool) (A : Finset Wide.Ticket) (n : ℕ) : Ticket :=
  if A.Nonempty then cif (rateTicket4 q big A n) else ⟨0,0,0,0⟩

theorem shiftTransfer (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) :
    DueWords.latePass L q big A = transfer L (shiftOffer q big A) := by
  by_cases h : A.Nonempty
  all_goals
    funext w n B
    cases n <;> simp [DueWords.latePass, shiftOffer, h, transfer]

def shiftStack (L B q l : ℕ) (big : Bool) (slots : List (Fin 4)) :=
  stackPrices q L B ceilingDepth
    (fun i => floorDue q (Ordinary2754.cap q) i l)
    (fun i => 8+i.val) (later4 q big) (shiftOffer q big) slots

theorem shiftStack_eq (L B q l : ℕ) (big : Bool) (slots : List (Fin 4)) (n : ℕ) :
    wordLayer ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i l)
      (program q 0).late (program q 0).fuel8 (later4 q big) (DueWords.latePass L q big)
      one slots n B = shiftStack L B q l big slots n := by
  have hv : DueWords.latePass L q big = (fun A => transfer L (shiftOffer q big A)) :=
    funext (shiftTransfer L q big)
  rw [hv]
  unfold shiftStack
  rw [← stackEq]
  · rfl
  decide +kernel

def shiftRear (L B q l : ℕ) (m : Mask) (big : Bool) (n : ℕ) :=
  let tail := shiftStack L B q q big (menuSlots (fun i => i ∈ m)) n
  match Wide.History2754.firstLoss (fun i => i ∈ m) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ m → j=i) then shiftStack L B q l big [i] n else tail
  | none => tail

theorem shiftRear_eq (L B q l : ℕ) (m : Mask) (big : Bool) (n : ℕ) :
    DueWords.back L q l m big n B = shiftRear L B q l m big n := by
  unfold DueWords.back shiftRear
  dsimp only
  cases e : Wide.History2754.firstLoss (fun i => i ∈ m) [0,1,2,3] with
  | none => exact shiftStack_eq L B q q big _ n
  | some i =>
    by_cases h : 2 ≤ i.val ∧ (∀ j,j ∈ m → j=i)
    · simp only [if_pos h]
      exact shiftStack_eq L B q l big [i] n
    · simp only [if_neg h]
      exact shiftStack_eq L B q q big _ n

#print axioms shiftRear_eq
end MenuDP.BatchMenu.Scalar.Direct.General
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
