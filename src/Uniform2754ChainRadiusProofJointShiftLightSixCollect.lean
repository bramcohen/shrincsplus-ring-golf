import Uniform2754ChainRadiusProofJointShiftLightSixSum
import Uniform2754ChainRadiusProofJointShiftLightSixSingles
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
open Wide.History2754.Draws
open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.FourPool




open Paired.Duty.Numeric

namespace SmallLane

def restPrice (P : Panel) (c s cut : ℕ) :=
  if c ≤ cut then P 0 2 c s else max (P 0 1 c s) (P 0 2 c s)

def singleWeight (k e l s : ℕ) (m : Mask) :=
  basisWeight 16 k (Paired.lanes e l) ∅ m s

theorem oneEq (k e l s cut : ℕ) (hc : k+e+l ≤ cut) (hcut : cut ≤ 4)
    (hs : s ≤ k+e+l) :
    (∑ m ∈ (univ.erase (∅:Mask)).filter (fun m => m.card=1), singleWeight k e l s m) =
      Singles.amount cut k e l s := by
  rw [Singles.exactPrice _ _ _ _ _ hc hcut hs]
  have eq : (univ.erase (∅:Mask)).filter (fun m => m.card=1) =
      univ.image (fun a : Fin 4 => ({a}:Mask)) := by decide +kernel
  rw [eq,sum_image]
  · simp [singleWeight,basisWeight]
  intro a _ b _ hab
  simpa using hab

def live (P : Panel) (k e l s cut : ℕ) :=
  let c := k+e+l
  let base := restPrice P c s cut
  livePrice k e l s * base +
    (if c ≤ cut then Singles.amount cut k e l s * (P 0 1 c s - base) else 0)

theorem liveBound (P : Panel) (k e l s cut : ℕ) (hc : k+e+l ≤ 4) (hcut : cut ≤ 4)
    (hs : s ≤ k+e+l) (zero : P 0 0 (k+e+l) s = 0) :
    (∑ m : Mask, singleWeight k e l s m * P 0 (min m.card 2) (k+e+l) s) ≤ live P k e l s cut := by
  let I := univ.erase (∅:Mask)
  let base := restPrice P (k+e+l) s cut
  let special := if k+e+l ≤ cut then P 0 1 (k+e+l) s - base else 0
  rw [←add_sum_erase _ _ (mem_univ (∅ : Mask))]
  simp only [card_empty,min_eq_left (by decide : 0≤2),zero,mul_zero,zero_add]
  refine le_trans (b:=∑ m ∈ I, (singleWeight k e l s m * base +
      (if m.card=1 then singleWeight k e l s m * special else 0))) (sum_le_sum fun m hm => ?_) ?_
  · have hm' := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hm).1)
    by_cases h : m.card=1
    · rw [if_pos h,←mul_add,h,min_eq_left (by decide : 1≤2)]
      apply Nat.mul_le_mul_left
      unfold special base restPrice
      split <;> omega
    rw [if_neg h,add_zero,min_eq_right (by omega : 2 ≤ m.card)]
    apply Nat.mul_le_mul_left
    unfold base restPrice
    split <;> omega
  rw [sum_add_distrib,←sum_filter,←sum_mul,←sum_mul]
  have eq : ∑ m ∈ I, singleWeight k e l s m = livePrice k e l s := by
    rw [liveEq k e l s (by omega) hs]
    simp [singleWeight,basisWeight,I]
  rw [eq]
  unfold live
  dsimp only
  refine Nat.add_le_add le_rfl ?_
  unfold special
  split
  · next h => rw [show ∑ m ∈ I.filter (fun m => m.card=1),singleWeight k e l s m =
        Singles.amount cut k e l s from oneEq _ _ _ _ _ h hcut hs]
  rw [mul_zero]

def due (P : Panel) (k e l s : ℕ) (t : Mask) :=
  let c := k+e+l
  if s+t.card ≤ c ∧ 2*t.card ≤ e+l then
    (fullCoeff 16 7 k (Paired.lanes e l) t true s + fullCoeff 16 7 k (Paired.lanes e l) t false s) *
    max (P t.card 1 c s) (P t.card 2 c s)
  else 0

theorem dueBound (P : Panel) (k e l s : ℕ) (off : Bool) (t : Mask) (ht : t ≠ ∅)
    (hs : s ≤ k+e+l) (zero : P t.card 0 (k+e+l) s = 0) :
    (∑ m,account P k e l s off m t) ≤ due P k e l s t := by
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
  have h : s < populationSize k (Paired.lanes e l)+1 := Nat.lt_succ_of_le hs
  unfold due
  dsimp only
  split
  · next cap =>
    rw [coveredFull _ _ _ _ _ _ _ h,coveredFull _ _ _ _ _ _ _ h,←sum_add_distrib,sum_mul]
    refine sum_le_sum fun m _ => ?_
    simp only [account,basisWeight,if_pos (nonempty_iff_ne_empty.mpr ht),one_mul]
    split
    · apply Nat.mul_le_mul_left
      have a := min_le_right m.card 2
      generalize min m.card 2=x at a ⊢
      interval_cases x <;> first | exact le_max_left _ _ | exact le_max_right _ _ | rw [zero]; exact Nat.zero_le _
    exact Nat.zero_le _
  · next cap =>
    refine le_of_eq (sum_eq_zero fun m _ => ?_)
    unfold account
    dsimp only
    rw [if_neg (by omega)]

def tally (P : Panel) (k e l cut : ℕ) (off : Bool) :=
  sumTo (fun s => (if off then 0 else live P k e l s cut) +
    ∑ t ∈ univ.erase (∅ : Mask), due P k e l s t) (k+e+l+1)

theorem tallyBound (P : Panel) (k e l cut : ℕ) (off : Bool) (hc : k+e+l≤4) (hcut : cut≤4)
    (zero : ∀ r c s, P r 0 c s = 0) :
    collect P k e l off ≤ tally P k e l cut off := by
  simp only [collect,tally,sumTo_eq]
  refine sum_le_sum fun s hs => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [sum_comm,←add_sum_erase _ _ (mem_univ (∅ : Mask))]
  refine Nat.add_le_add ?_ (sum_le_sum fun t ht => dueBound _ _ _ _ _ _ _ (mem_erase.mp ht).1 h (zero ..))
  cases off
  · simp only [account,card_empty,mul_zero,add_zero,h,Nat.zero_le,
      Bool.false_eq_true,not_false_eq_true,and_true,true_and,if_true,if_false]
    exact liveBound P k e l s cut hc hcut h (zero ..)
  simp [account]
#print axioms tallyBound
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
