import Uniform2754ChainWarmProofTraceLagHornerDebtBand
import Uniform2754ChainWarmProofTraceLagHornerDebtPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}

open Lag.Horner.Choice.Pool (payout)

def lateTotal (q : ℕ) (d : Fin 4) (k j : ℕ) (m : Mask) :=
  ∑ v : Mask,∑ b ∈ range (q-k+1),payout (q-k) 2 b *
    (if b < 26 then ∑ c ∈ range (j+b+1), backMax v j b c * debtTotal q d k j b c m v else 0)

def lateUnit (q : ℕ) := ((2^500:ℕ):ℚ) * debtUnit q

theorem lateUnitPos (q : ℕ) : 0 < lateUnit q := mul_pos (by positivity) (debtUnitPos q)

theorem lateTotalEq (q : ℕ) (d : Fin 4) (k j : ℕ) (m : Mask) (hk : k ≤ q) (hj : j ≤ k) :
    max 0 (Tight.tailCost sharedRaw.expand q 26 d (Send.endPrice WarmCore.Cube16B8.data) k j m) =
      (lateTotal q d k j m:ℚ)/lateUnit q := by
  refine (congrArg (max (0:ℚ)) ?_).trans (max_eq_right
    (div_nonneg (Nat.cast_nonneg _) (lateUnitPos q).le))
  simp only [Tight.tailCost,lateTotal,bandPayout,Nat.cast_sum,sum_div,Nat.cast_mul]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro b hb
  rw [mul_div_assoc]
  congr 1
  split
  · simp only [Nat.cast_sum,sum_div,Nat.cast_mul]
    apply sum_congr rfl
    intro c _
    have := mem_range.mp hb
    rw [backMaxEq,debtTotalEq _ _ _ _ _ _ _ _ (by omega) hj,lateUnit,div_mul_div_comm]
  simp

def earlyTotal (q : ℕ) (d : Fin 4) (l : ℕ) :=
  ∑ m ∈ Bands.first d,∑ a ∈ range (q-l+1),payout (q-l) 2 a *
    (if a<26 then ∑ j ∈ range (l+a+1),frontMax m l a j * lateTotal q d (l+a) j m else 0)

def earlyUnit (q : ℕ) := ((2^500:ℕ):ℚ) * lateUnit q

theorem earlyUnitPos (q : ℕ) : 0 < earlyUnit q := mul_pos (by positivity) (lateUnitPos q)

theorem earlyTotalEq (q : ℕ) (d : Fin 4) (l : ℕ) (hl : l ≤ q) :
    max 0 (Tight.roughCost sharedRaw.expand q 26 d (Send.midPrice Bulk.Capped.grid.m)
      (Send.endPrice WarmCore.Cube16B8.data) l) =
      (earlyTotal q d l:ℚ)/earlyUnit q := by
  refine (congrArg (max (0:ℚ)) ?_).trans (max_eq_right
    (div_nonneg (Nat.cast_nonneg _) (earlyUnitPos q).le))
  simp only [Tight.roughCost,earlyTotal,bandPayout,Nat.cast_sum,sum_div,Nat.cast_mul]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro a ha
  rw [mul_div_assoc]
  congr 1
  split
  · simp only [Nat.cast_sum,sum_div,Nat.cast_mul]
    apply sum_congr rfl
    intro j hj
    simp only [mem_range] at ha hj
    rw [frontMaxEq,lateTotalEq _ _ _ _ _ (by omega) (by omega),earlyUnit,div_mul_div_comm]
  simp

#print axioms earlyTotalEq

def discarded (T : Frames i) (B : WidthBasis i) (l : ℕ) :=
  ∑ a : Fin 3, B.units a * (T a).debt.getD l 0

def withheldNat (T : Frames i) (B : WidthBasis i) (d : Fin 4) :=
  ∑ l ∈ range (i.val+2), discarded T B l * earlyTotal (i.val+1) d l

theorem remainderEq (T : Frames i) (B : WidthBasis i) :
    withheld T = ∑ d : Fin 4, entryRate B * (withheldNat T B d:ℚ) := by
  simp only [withheld,withheldNat,Nat.cast_sum,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  have h : l ≤ i.val+1 := Nat.le_of_lt_succ (mem_range.mp hl)
  have e : rates i (.inr l) =
      ∑ d : Fin 4, (earlyTotal (i.val+1) d l:ℚ)/earlyUnit (i.val+1) := by
    simp only [rates,Bulk.GridInvoice.bill]
    apply sum_congr rfl
    intro d _
    exact earlyTotalEq _ d _ h
  rw [e,max_eq_right (sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _)
    (earlyUnitPos _).le),mul_sum]
  apply sum_congr rfl
  intro d _
  simp only [discarded,Nat.cast_mul,Nat.cast_sum,B.exactRate,sum_mul,mul_sum]
  apply sum_congr rfl
  intro a _
  unfold entryRate earlyUnit lateUnit debtUnit denominatorAt
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

#print axioms remainderEq
