import Uniform2754ChainRadiusProofJointShiftLightRow
import Uniform2754ChainRadiusProofJointShiftLightPrune
import Uniform2754ChainRadiusProofJointShiftLightTrial
import Uniform2754ChainRadiusProofJointShiftLightCube
import Uniform2754ChainRadiusProofJointShiftLightDepth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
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

theorem trialNoDue0 : ∀ m : Mask, (0:Fin 4)∈m →
    ∀ b : Fin 2, emptyFront 0 3 0 (b.val+2) m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialNoDue1 : ∀ m : Mask, (1:Fin 4)∈m →
    ∀ b : Fin 2, emptyFront 0 3 1 (b.val+2) m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialNoDue2 : ∀ m : Mask, (2:Fin 4)∈m →
    ∀ b : Fin 2, emptyFront 0 3 2 (b.val+2) m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialNoDue3 : ∀ m : Mask, (3:Fin 4)∈m →
    ∀ b : Fin 2, emptyFront 0 3 3 (b.val+2) m 1 := by
  unfold emptyFront
  decide +kernel

theorem trialNoDue : ∀ d : Fin 4, ∀ m : Mask, d∈m →
    ∀ b : Fin 2, emptyFront 0 3 d (b.val+2) m 1 := by
  intro d
  fin_cases d
  · exact trialNoDue0
  · exact trialNoDue1
  · exact trialNoDue2
  · exact trialNoDue3
#print axioms trialNoDue
end WideFinal
end

section
section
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



def cutLanes (n : ℕ) (d : Fin 4) (w : Window) (b L : ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 26 (b-L)), ∑ t ∈ admissibleAges b w.x p,
    ∑ D ∈ Ico (L+1) (b-p+1), ∑ k ∈ range (D+1),
      coldRows n d w 0 0 (p-t) (D-k) *
        (hotRows n d w 0 0 t k * F p t false D k + quietRows n d w 0 0 t k * F p t true D k)

theorem cutLanesEq (n : ℕ) (d : Fin 4) (w : Window) (b L : ℕ) (F : OwnerFee)
    (free : ∀ p t a D k, D ≤ L → F p t a D k = 0) :
    splitLanes n d w 0 0 b w.x F = cutLanes n d w b L F := by
  unfold splitLanes cutLanes
  let X := fun p => ∑ t ∈ admissibleAges b w.x p,
    ∑ D ∈ range (b-p+1), ∑ k ∈ range (D+1),
      coldRows n d w 0 0 (p-t) (D-k) *
        (hotRows n d w 0 0 t k * F p t false D k + quietRows n d w 0 0 t k * F p t true D k)
  trans ∑ p ∈ range (min 26 (b-L)), X p
  · symm
    refine sum_subset (range_mono (by omega)) ?_
    intro p hp hn
    simp only [mem_range] at hp hn
    refine sum_eq_zero fun t _ => sum_eq_zero fun D hD => sum_eq_zero fun k _ => ?_
    have h := mem_range.mp hD
    simp only [free p t _ D k (by omega),mul_zero,add_zero]
  · refine sum_congr rfl fun p _ => sum_congr rfl fun t _ => ?_
    symm
    refine sum_subset (fun D h => mem_range.mpr (mem_Ico.mp h).2) ?_
    intro D hd hn
    simp only [mem_range,mem_Ico] at hd hn
    refine sum_eq_zero fun k _ => ?_
    simp only [free p t _ D k (by omega),mul_zero,add_zero]

theorem cutCache (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r L : ℕ)
    (ok : emptyFront r n d (n-w.k) m L) :
    cached R n d w s m r = cutLanes n d w (n-w.k) L (chosenFees R n d m r (n-w.k) s w.x) :=
  cutLanesEq _ _ _ _ _ _ (fun p t a D k => noFee ok R s w.x p t a D k)

theorem cutThree (R : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask)
    (h : d∈m) (small : w.k≤1) :
    cached R 3 d w s m 0 = cutLanes 3 d w (3-w.k) 1 (chosenFees R 3 d m 0 (3-w.k) s w.x) := by
  apply cutCache
  have z := trialNoDue d m h ⟨3-w.k-2,by omega⟩
  dsimp at z
  rwa [show 3-w.k-2+2=3-w.k by omega] at z
#print axioms cutThree
end WideFinal
end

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




theorem cutCube (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r L : ℕ)
    (ok : emptyFront r n d (n-w.k) m L) :
    cached R n d w s m r ≤ cutLanes n d w (n-w.k) L (cubeFees R n d m r (n-w.k) s w.x) := by
  rw [cutCache R n d w s m r L ok]
  unfold cutLanes
  exact sum_le_sum fun p _ => sum_le_sum fun t _ => sum_le_sum fun D _ => sum_le_sum fun k _ =>
    Nat.mul_le_mul_left _ (Nat.add_le_add
      (Nat.mul_le_mul_left _ (cubeFeesBound _ _ _ _ _ _ _ _ _ _ _ _ _))
      (Nat.mul_le_mul_left _ (cubeFeesBound _ _ _ _ _ _ _ _ _ _ _ _ _)))

def frontThree (R : ℕ) (i : Fin 3) (d : Fin 4) (inc fst : Bool) (w : Window) (E L : ℕ) :=
  let z := advance w E L
  let H := fun t : Bool => if t then L else E
  if z.k≤1 then
    ∑ s ∈ range (z.k+1), ∑ m ∈ Paired.Duty.selected d inc fst,
      if (Partial.due inc d m).card = 0 then
        weight 5 (Event.width i) w.k H 3 (3-z.k) (E+L) s (Partial.due inc d m) m *
          cutLanes 3 d z (3-z.k) 1 (cubeFees R 3 d m 0 (3-z.k) s z.x)
      else 0
  else 0

theorem boundThree (R : ℕ) (i : Fin 3) (d : Fin 4) (inc fst : Bool) (w : Window) (E L : ℕ)
    (hi : w.k+E+L≤3) :
    contracted 5 R i 3 d inc fst w E L ≤ frontThree R i d inc fst w E L := by
  by_cases lo : 2≤w.k+E+L
  · rw [zeroSmallContract R i d inc fst w E L lo hi]
    exact Nat.zero_le _
  have hl : (advance w E L).k≤1 := by simp only [advance]; omega
  unfold contracted frontThree
  dsimp only
  rw [if_pos hl]
  refine sum_le_sum fun s _ => sum_le_sum fun m hm => ?_
  split
  · next h =>
    rw [h]
    refine Nat.mul_le_mul_left _ (cutCube _ _ _ _ _ _ _ _ ?_)
    have dm : d∈m := (mem_filter.mp (mem_filter.mp hm).1).2
    have z := trialNoDue d m dm ⟨3-(advance w E L).k-2,by omega⟩
    dsimp only at z
    rwa [show 3-(advance w E L).k-2+2=3-(advance w E L).k by omega] at z
  · next h =>
    have hx : ¬(Partial.due inc d m).card * 2 ≤ E+L := by omega
    simp [weight,eligibleWeight,hx,show E+L≤5 by omega]

#print axioms boundThree
end WideFinal
end

section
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






open Wide.History2754.Draws



def quoteFees (R n : ℕ) (d : Fin 4) (l : Mask) (r b s A : ℕ) : OwnerFee :=
  fun p t a D k => topDiv (joinedTable r n d l s b A p t a D k) R (LatePair.Joint.common (2^500) n)

theorem quoteFeesEq (R n : ℕ) (d : Fin 4) (l : Mask) (r b s A : ℕ) :
    quoteFees R n d l r b s A = cubeFees R n d l r b s A := by
  funext p t a D k
  simp only [quoteFees,cubeFees,joinedTableEq]

theorem quoted (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r L : ℕ)
    (ok : emptyFront r n d (n-w.k) m L) :
    cached R n d w s m r ≤ cutLanes n d w (n-w.k) L (quoteFees R n d m r (n-w.k) s w.x) := by
  rw [quoteFeesEq]
  exact cutCube _ _ _ _ _ _ _ _ ok

#print axioms quoted
end WideFinal
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open Wide.History2754.Draws
namespace WideFinal


open PhysicalSum.ChainRim


theorem rearCheckThree : ∀ big : Bool, ∀ i, rearCheck 3 big i=true := by decide +kernel
theorem rearThree (h : ℕ) (big : Bool) : emptyBelow 4 (finalRows 3 h univ big) :=
  rearComplete 3 h big (rearCheckThree big)
#print axioms rearThree
end WideFinal
end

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






open Wide.History2754.Draws




theorem bareRankZero : ∀ v : Mask, v ≠ univ → cubeRank 0 v 0 0 0 = 0 := by decide +kernel

theorem rearFree (d : Fin 4) (b lim : ℕ) (l : Mask) (D j a : ℕ) (ok : D+a≤3) :
    integerGroup 3 d b lim l univ D j a = 0 := by
  simp only [integerGroup,sparseCell,loopEq]
  refine sum_eq_zero fun B _ => sum_eq_zero fun r _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun h hh => ?_
  rw [mem_range] at hh
  split
  · have z := rearThree (lateClass univ lim) B.high (D-x+a+r) (by omega)
    simp only [z,raiseTicket,zero_mul,mul_zero]
  rfl

theorem emptyQuote (R : ℕ) (d : Fin 4) (l : Mask) (b A D k : ℕ) (a : Bool)
    (ok : D+(neutral 3 d 0 0 b A 0 0 0).ctx.extra ≤ 3) :
    quoteFees R 3 d l 0 b 0 A 0 0 a D k = 0 := by
  rw [quoteFeesEq]
  unfold cubeFees
  suffices h : cubeTable 0 3 d l 0 b A 0 0 a D k = 0 by rw [h,zeroTop]
  simp only [cubeTable,sumTo_eq,multiplyEq,if_true,show (if a then 0 else (0:ℕ)-1)=0 by simp]
  refine sum_eq_zero fun v _ => sum_eq_zero fun j _ => ?_
  by_cases hj : j = 0
  · subst j
    by_cases hv : v = univ
    · subst v
      refine mul_eq_zero_of_right _ (sum_eq_zero fun c hc => sum_eq_zero fun i _ => ?_)
      rw [mem_range] at hc
      simp only [dotDigit,rearFree d b _ l D i c (by omega),zero_mul]
    rw [bareRankZero _ hv,zero_mul]
  · simp [cubeRank,hj]

theorem quoteSample : quoteFees (2^500) 3 0 {0} 0 2 0 0 0 0 true 2 0 = 0 :=
  emptyQuote _ _ _ _ _ _ _ _ (by decide +kernel)

#print axioms quoteSample
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
