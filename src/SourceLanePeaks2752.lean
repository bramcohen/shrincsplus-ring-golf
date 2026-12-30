import SourceGrouped2752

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

def aTick (P : Shelf) (u : ℕ) (b : Fin 11) (m : Mask) (k n t j : ℕ) (z : Bool) :=
  if z ∧ j=k+n then 0 else
    splitPrice (P u b 0) (P u b 2) (decide (t=0)) b.val (2^500) (k+n) (n-t) t j (maskSlot m) z

def dTick (E : Catalogue) (v : Mask) (k n t j : ℕ) :=
  finalCost E 8 (2^500) (k+n) (n-t) t j (maskSlot v)

def peakNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => max (peakNat f n) (f (n+1))

theorem aTick_eq (P : Shelf) (u : ℕ) (b : Fin 11) (m : Mask) (k n t j : ℕ) (z : Bool) :
    lanes P (2^500) u b m k n t j z = (aTick P u b m k n t j z : ℚ) / 2^500 := by
  unfold lanes aTick
  split <;> simp

theorem dTick_eq (E : Catalogue) (v : Mask) (k n t j : ℕ) :
    finalLane E (2^500) v k n t j = (dTick E v k n t j : ℚ) / 2^500 := by
  simp only [finalLane,dTick,Nat.cast_pow,Nat.cast_ofNat]

theorem peak_eq (f : ℕ → ℕ) (n : ℕ) :
    peak (fun i => (f i : ℚ) / 2^500) n = (peakNat f n : ℚ) / 2^500 := by
  induction n with
  | zero =>
    rw [peak,peakNat]
    exact max_eq_right (by positivity)
  | succ n ih =>
    rw [peak,peakNat,ih]
    rcases le_total (peakNat f n) (f (n+1)) with h | h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr h) (by positivity : (0 : ℚ) ≤ 2^500))]
    · rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr h) (by positivity : (0 : ℚ) ≤ 2^500))]

def frontPeak (P : Shelf) (u : ℕ) (m : Mask) (k n j : ℕ) :=
  peakNat (fun t => aTick P u 7 m k n t j false + aTick P u 7 m k n t j true) n

def rearPeak (E : Catalogue) (v : Mask) (j b c : ℕ) :=
  peakNat (fun t => dTick E v j b t c) b

theorem frontPeak_eq (P : Shelf) (u : ℕ) (m : Mask) (k n j : ℕ) :
    peak (fun t => lanes P (2^500) u 7 m k n t j false +
      lanes P (2^500) u 7 m k n t j true) n =
    (frontPeak P u m k n j : ℚ) / 2^500 := by
  unfold frontPeak
  rw [← peak_eq]
  simp only [aTick_eq,Nat.cast_add,add_div]

theorem rearPeak_eq (E : Catalogue) (v : Mask) (j b c : ℕ) :
    peak (fun t => finalLane E (2^500) v j b t c) b =
    (rearPeak E v j b c : ℚ) / 2^500 := by
  unfold rearPeak
  rw [← peak_eq]
  simp only [dTick_eq]

#print axioms aTick_eq
#print axioms dTick_eq
#print axioms peak_eq
#print axioms frontPeak_eq
#print axioms rearPeak_eq
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
