import Uniform2754ChainRadiusProofJointShiftLightQuoteTest
import Uniform2754ChainWarmProofFourPrice
import Uniform2754ChainRadiusProofJointShiftLightHeadFour
import Uniform2754ChainRadiusProofJointShiftLightLaneStrong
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
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool



def fourGroup (D y a f g : ℕ) := sumTo (fun r => upperCell D y a r f g) 5

theorem fourGroupLe (d : Fin 4) (b lim : ℕ) (m v : Mask) (D y a : ℕ)
    (first : m ∈ Bands.first d) (small : lim ≤ 2) (budget : D+a ≤ 4) :
    integerGroup 4 d b lim m v D y a ≤ fourGroup D y a m.card v.card := by
  unfold integerGroup fourGroup
  rw [sum_eq_single_of_mem Region.short (by simp),sumTo_eq]
  · refine sum_le_sum fun r _ => ?_
    exact upperCellBound (count:=4-b) (lim:=lim) budget (by omega)
      (frontMenu d m first) (fun _ => backMenu v lim small)
  intro B _ h
  simp only [sparseCell,loopEq]
  refine sum_eq_zero fun r hr => sum_eq_zero fun x hx => sum_eq_zero fun k hk => ?_
  rw [mem_range] at hk hr hx
  split
  · cases B
    · contradiction
    · simp [leftWeight, Region.left,show ¬12 < x by omega]
    · simp [rightWeight, Region.right,show ¬12 < D-x+a+r by omega]
  rfl

def fourRow (z : Cell) (f g D k : ℕ) :=
  sumTo (fun a => sumTo (fun j =>
    let x := fourGroup D j a f g
    if x=0 then 0 else
      x * (D.factorial * z.ctx.extra.descFactorial a) *
        sleepy (bare z.ctx.active) (tailSleep z D k a) (z.ctx.recent-k-a) j *
        2048^(4*4-(D+a+tailSleep z D k a))) 5) (z.ctx.extra+1)

theorem fourRowLe (z : Cell) (d : Fin 4) (b : ℕ) (m v : Mask) (D k : ℕ)
    (first : m ∈ Bands.first d) (small : z.limit ≤ 2) (budget : D+z.ctx.extra ≤ 4) :
    directRow z 4 d b m v D k ≤ fourRow z m.card v.card D k := by
  simp only [directRow,fourRow,sumTo_eq,dotDigit]
  refine sum_le_sum fun a ha => sum_le_sum fun j _ => ?_
  rw [mem_range] at ha
  have h := fourGroupLe d b z.limit m v D j a first small (by omega)
  split
  · next e => rw [e] at h; simp [Nat.eq_zero_of_le_zero h]
  iterate 3 apply Nat.mul_le_mul_right
  exact h

#print axioms fourRowLe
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
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool




def fourTable (b f s A p t : ℕ) (a : Bool) (D k : ℕ) :=
  ∑ v : Mask, sumTo (fun j =>
    multiply (cubeRank s v p (if a then t else t-1) j) (fun _ =>
      fourRow (neutral 4 0 s 0 b A p t j) f v.card D k)) 3

def fourFee (R : ℕ) (b f s A p t : ℕ) (a : Bool) (D k : ℕ) :=
  topDiv (fourTable b f s A p t a D k) R (LatePair.Joint.common (2^500) 4)

theorem fourFeeBound (R : ℕ) (d : Fin 4) (m : Mask) (b s A p t : ℕ) (a : Bool) (D k : ℕ)
    (first : m ∈ Bands.first d) (hs : s+p≤2) (budget : D+p ≤ b) (hb : b ≤ 4) :
    quoteFees R 4 d m 0 b s A p t a D k ≤ fourFee R b m.card s A p t a D k := by
  rw [quoteFeesEq]
  unfold cubeFees fourFee
  apply Nat.div_le_div_right
  apply Nat.sub_le_sub_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  simp only [cubeTable,fourTable,sumTo_eq,multiplyEq,if_true]
  refine sum_le_sum fun v _ => ?_
  rw [show 4+1=3+2 by rfl,sum_range_add _ 3 2]
  have z (j : ℕ) : cubeRank s v p (if a then t else t-1) (3+j)=0 := by
    simp only [cubeRank,if_neg (show ¬ 3+j ≤ s+p by omega)]
  simp only [z,zero_mul,sum_const_zero,add_zero]
  refine sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_
  have cap (z : ℕ) : (if 4-(4-s-p) ≤ 5 then 4-(4-s-p) else z) ≤ 2 := by
    rw [if_pos (show 4-(4-s-p) ≤ 5 by omega)];omega
  have h := fourRowLe (neutral 4 d s 0 b A p t j) d b m v D k first
    (cap _)
    (by change D+(4-s-p-(b-p)) ≤ 4; omega)
  exact h

#print axioms fourFeeBound

def highFees (b A : ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 26 (b-1)), ∑ t ∈ admissibleAges b A p,
    ∑ D ∈ Ico 2 (b-p+1), ∑ k ∈ range (D+1),
      multiply (highLane (b-A) (p-t) (D-k) * highLane A t k) (fun _ =>
        F p t false D k + F p t true D k)

theorem highFeesBound (q : ℕ) (hq : q ≤ 28) (d : Fin 4) (w : Window)
    (G F : OwnerFee)
    (h : ∀ p t a D k, 2 ≤ D → D+p ≤ q-w.k →
      G p t a D k ≤ F p t a D k) :
    cutLanes q d w (q-w.k) 1 G ≤ highFees (q-w.k) w.x F := by
  unfold cutLanes highFees
  refine sum_le_sum fun p hp => sum_le_sum fun t _ =>
    sum_le_sum fun D hD => sum_le_sum fun k _ => ?_
  rw [mem_range] at hp
  rw [mem_Ico] at hD
  rw [multiplyEq, mul_assoc (highLane ..),mul_add (highLane ..),← coldEq,← hotEq,← quietEq]
  exact Nat.mul_le_mul (coldLaneStrong q hq _ _ _ _) (Nat.add_le_add
    (Nat.mul_le_mul (hotLaneStrong q hq _ _ _ _ _) (h _ _ _ _ _ hD.1 (by omega)))
    (Nat.mul_le_mul (hotLaneStrong q hq _ _ _ _ _) (h _ _ _ _ _ hD.1 (by omega))))

def fourLive (R b A s f : ℕ) := highFees b A (fourFee R b f s A)

theorem fourLiveBound (R : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask)
    (first : m ∈ Bands.first d) (ok : s ≤ w.k) :
    cached R 4 d w s m 0 ≤ fourLive R (4-w.k) w.x s m.card := by
  refine (quoted _ _ _ _ _ _ _ _ (frontFour _ _ _ _ (Nat.zero_le _))).trans ?_
  refine highFeesBound _ (by decide) _ _ _ _ fun p t a D k hD hp => ?_
  exact fourFeeBound _ _ _ _ _ _ _ _ _ _ _ first (by omega) hp (by omega)

#print axioms fourLiveBound
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
