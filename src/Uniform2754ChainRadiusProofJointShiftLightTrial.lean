import Uniform2754ChainRadiusProofJointShiftLightCube
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal


set_option maxHeartbeats 4500000




open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP


set_option maxHeartbeats 7500000
set_option maxRecDepth 44000


open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift
def emptyFront (r n : ℕ) (d : Fin 4) (b : ℕ) (l : Mask) (L : ℕ) :=
  ∀ big : Bool, ∀ x h : Fin (L+1), h.val ≤ x.val →
    (if r=0 then initialRows n d (n-b) l big x.val 0 h.val else
      groupInitial r n d (n-b) l big x.val 0 h.val) = 0

theorem noBasic {n : ℕ} {d : Fin 4} {b : ℕ} {l : Mask} {L : ℕ} (ok : emptyFront 0 n d b l L)
    (lim : ℕ) (v : Mask) {D : ℕ} (hD : D≤L) (j a : ℕ) :
    integerGroup n d b lim l v D j a = 0 := by
  simp only [integerGroup,sparseCell,loopEq]
  refine sum_eq_zero fun B _ => sum_eq_zero fun r _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun h hh => ?_
  rw [mem_range] at hh
  split
  · have z : initialRows n d (n-b) l B.high x 0 h = 0 :=
      ok B.high ⟨x,by omega⟩ ⟨h,by omega⟩ (show h ≤ x by omega)
    simp [z,raiseTicket]
  rfl

theorem noGroup {r n : ℕ} {d : Fin 4} {b : ℕ} {l : Mask} {L : ℕ} (ok : emptyFront r n d b l L)
    (hr : r≠0) (lim : ℕ) (v : Mask) {D : ℕ} (hD : D≤L) (j a : ℕ) :
    integerGroupG r n d b lim l v D j a = 0 := by
  simp only [integerGroupG,sparseCell,loopEq]
  refine sum_eq_zero fun B _ => sum_eq_zero fun w _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun h hh => ?_
  rw [mem_range] at hh
  split
  · have z := ok B.high ⟨x,by omega⟩ ⟨h,by omega⟩ (show h ≤ x by omega)
    rw [if_neg hr] at z
    simp [z,raiseTicket]
  rfl

theorem zeroTop (R c : ℕ) : topDiv 0 R c = 0 := by
  by_cases h : c=0
  · simp [h,topDiv]
  apply Nat.div_eq_of_lt
  simp only [zero_mul,zero_add]
  omega

theorem noFee {r n : ℕ} {d : Fin 4} {b : ℕ} {l : Mask} {L : ℕ} (ok : emptyFront r n d b l L)
    (R s A p t : ℕ) (a : Bool) (D k : ℕ) (hD : D≤L) :
    chosenFees R n d l r b s A p t a D k = 0 := by
  by_cases hr : r=0
  · subst r
    simp [chosenFees,basicWords,directTable,directRow,dotDigit,noBasic ok _ _ hD,zeroTop]
  simp [chosenFees,hr,groupWords,directTableG,directRowG,dotDigitG,noGroup ok hr _ _ hD,zeroTop]

theorem smallFront : emptyFront 0 3 0 0 {0} 0 := by
  unfold emptyFront
  decide +kernel

theorem smallCharge (R s A p t : ℕ) (a : Bool) (k : ℕ) :
    chosenFees R 3 0 {0} 0 0 s A p t a 0 k = 0 :=
  noFee smallFront _ _ _ _ _ _ _ _ le_rfl
#print axioms smallCharge
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
