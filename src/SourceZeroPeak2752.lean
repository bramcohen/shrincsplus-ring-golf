import SourceSliceDirect2752
import SourceRoundOrder2752

/-! SourceLean2752.md, Exact dyadic terminal path. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

theorem peak_at_zero (f : ℕ → ℕ) (n : ℕ) (h : ∀ t ≤ n, f t ≤ f 0) :
    peakNat f n = f 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [peakNat, ih (fun t ht => h t (by omega)), max_eq_left (h _ le_rfl)]

theorem front_tick_le (u : ℕ) (m : Mask) (k n t j : ℕ) (z : Bool)
    (hq : k+n ≤ 28) (hj : j ≤ k+n) (ht : t ≤ n) :
    sliceTick shelf u 7 m k n t j z ≤ sliceTick shelf u 7 m k n 0 j z := by
  have h := Peak2752.first_le (allRanks u 7 (by decide) 0 (Or.inl rfl))
    (allRanks u 7 (by decide) 2 (Or.inr rfl)) (by decide)
    (unit := 2^500) (k := k) (l := n-t) (t := t) (j := j) (by positivity)
    (by omega) (by omega) (decide (t=0)) (fun e => of_decide_eq_true e) (maskSlot m) z
  rw [show k+(n-t)+t = k+n by omega, Nat.sub_add_cancel ht] at h
  simp only [sliceTick, sliceSplit_eq, Nat.sub_zero]
  split
  · exact le_rfl
  · exact h

theorem rear_tick_le (m : Mask) (k n t j : ℕ)
    (hq : k+n ≤ 28) (hj : j ≤ k+n) (ht : t ≤ n) :
    sliceLast HistU16B8N1.catalogue m k n t j ≤ sliceLast HistU16B8N1.catalogue m k n 0 j := by
  have h := Peak2752.last_le HistU16B8N1.checked
    (unit := 2^500) (k := k) (l := n-t) (t := t) (j := j) (by positivity)
    (by omega) (by omega) (maskSlot m)
  rw [show k+(n-t)+t = k+n by omega, Nat.sub_add_cancel ht] at h
  simp only [sliceLast, sliceFinal_eq, Nat.sub_zero]
  exact h

def frontZero (u : ℕ) (m : Mask) (k n j : ℕ) :=
  if k+n ≤ 28 ∧ j ≤ k+n then
    sliceTick shelf u 7 m k n 0 j false + sliceTick shelf u 7 m k n 0 j true
  else slicePeak shelf u m k n j

def rearZero (m : Mask) (k n j : ℕ) :=
  if k+n ≤ 28 ∧ j ≤ k+n then sliceLast HistU16B8N1.catalogue m k n 0 j
  else sliceRear HistU16B8N1.catalogue m k n j

theorem frontZero_eq : frontZero = slicePeak shelf := by
  funext u m k n j
  unfold frontZero
  split
  next h =>
    symm
    unfold slicePeak
    exact peak_at_zero _ n fun t ht => Nat.add_le_add
      (front_tick_le u m k n t j false h.1 h.2 ht)
      (front_tick_le u m k n t j true h.1 h.2 ht)
  next => rfl

theorem rearZero_eq : rearZero = sliceRear HistU16B8N1.catalogue := by
  funext m k n j
  unfold rearZero
  split
  next h =>
    symm
    unfold sliceRear
    exact peak_at_zero _ n fun t ht => rear_tick_le m k n t j h.1 h.2 ht
  next => rfl

#print axioms peak_at_zero
#print axioms front_tick_le
#print axioms rear_tick_le
#print axioms frontZero_eq
#print axioms rearZero_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
