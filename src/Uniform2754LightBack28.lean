import Uniform2754LightStackRows
import Uniform2754LightShiftStack

/-! UNTESTED. Every back word uses the scalar stack, including the
one-slot case. Only the rate rule changes between the two modes. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxRecDepth 20000

namespace MenuDP.BatchMenu.Scalar.Direct.General

open Shift

def rearStack (shift : Bool) (L B q l : ℕ) (big : Bool) (slots : List (Fin 4)) :=
  stack28 q L B ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i l)
    (fun i => 8+i.val) (if shift then later4 q big else later q big)
    (if shift then shiftOffer q big else lateOffer q big) slots

theorem rearStack_eq (shift : Bool) (L B q l : ℕ) (big : Bool) (slots : List (Fin 4)) (n : ℕ) :
    wordLayer ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i l)
      (program q 0).late (program q 0).fuel8 (if shift then later4 q big else later q big)
      (if shift then ShiftWords.latePass L q big else latePass L q big) one slots n B =
      rearStack shift L B q l big slots n := by
  unfold rearStack
  rw [← stack28_eq _ _ _ _ _ _ _ _ _ _ late_enough]
  have h0 : latePass L q big = (fun A => transfer L (lateOffer q big A)) :=
    funext (lateTransfer L q big)
  have h1 : ShiftWords.latePass L q big = (fun A => transfer L (shiftOffer q big A)) :=
    funext (shiftTransfer L q big)
  rw [h0, h1]
  cases shift <;> rfl

def back28 (shift : Bool) (L B q l : ℕ) (m : Mask) (big : Bool) (n : ℕ) :=
  let tail := rearStack shift L B q q big (menuSlots (fun i => i ∈ m)) n
  match Wide.History2754.firstLoss (fun i => i ∈ m) [0,1,2,3] with
  | some i =>
    if 2 ≤ i.val ∧ (∀ j,j ∈ m → j=i) then rearStack shift L B q l big [i] n else tail
  | none => tail

theorem back28_eq (shift : Bool) (L B q l : ℕ) (m : Mask) (big : Bool) (n : ℕ) :
    (if shift then ShiftWords.back L q l m big else BatchMenu.back L q l m big) n B =
      back28 shift L B q l m big n := by
  -- Reduce the mode `if`s with `simp only` first. Left in place, `exact` up to defeq makes the
  -- unifier unfold `wordLayer`/`later` (lazy delta prefers them over `ite`) and exhausts memory.
  have r : ∀ l' slots, wordLayer ceilingDepth (fun i => floorDue q (Ordinary2754.cap q) i l')
      (program q 0).late (program q 0).fuel8 (if shift then later4 q big else later q big)
      (if shift then ShiftWords.latePass L q big else latePass L q big) one slots n B =
      rearStack shift L B q l' big slots n := fun l' slots => rearStack_eq shift L B q l' big slots n
  cases shift
  · simp only [Bool.false_eq_true, ↓reduceIte] at r ⊢
    unfold BatchMenu.back back28
    dsimp only
    cases e : Wide.History2754.firstLoss (fun i => i ∈ m) [0,1,2,3] with
    | none => exact r q _
    | some i =>
      by_cases h : 2 ≤ i.val ∧ (∀ j,j ∈ m → j=i)
      · simp only [if_pos h]
        rw [← r l [i]]
        simp only [wordLayer]
      · simp only [if_neg h]
        exact r q _
  · simp only [↓reduceIte] at r ⊢
    unfold ShiftWords.back back28
    dsimp only
    cases e : Wide.History2754.firstLoss (fun i => i ∈ m) [0,1,2,3] with
    | none => exact r q _
    | some i =>
      by_cases h : 2 ≤ i.val ∧ (∀ j,j ∈ m → j=i)
      · simp only [if_pos h]
        rw [← r l [i]]
        simp only [wordLayer]
      · simp only [if_neg h]
        exact r q _

#print axioms back28_eq
end MenuDP.BatchMenu.Scalar.Direct.General
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
