import Uniform2754ChainWarmProofTraceLagHornerDebt
import Uniform2754ChainRimSix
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
open PhysicalSum.ChainRim (broadCost)

def debtUnit (q : ℕ) := MenuDP.factor q 0 * MenuDP.factor q q * Send.Sleep.denom q 0 0

theorem debtUnitPos (q : ℕ) : 0 < debtUnit q := by
  have h := denominatorAtPos q
  unfold denominatorAt at h
  have e := factorOk q 0
  have f := factorOk q q
  unfold debtUnit
  exact mul_pos (mul_pos e f) (pos_of_mul_pos_right h (by positivity))

def debtCell (q : ℕ) (d : Fin 4) (k j b c : ℕ) (m v : Mask) (s p y : ℕ) :=
  menuNat q d ((k,Send.Sleep.capAt q (j+b),m,v),s,p,y) * p.factorial *
    2048^(q-(s+p)) * (k-j).descFactorial s * payout (q-(k+b)) 3 p * hot q (s,p,y) c

theorem debtCellEq (q : ℕ) (d : Fin 4) (k j b c : ℕ) (m v : Mask) (s p y : ℕ)
    (h : s+p ≤ q) :
    menuAt q d ((k,Send.Sleep.capAt q (j+b),m,v),s,p,y) *
      broadCost s (k-j) (q-c) c (q-(k+b)) p y =
    (debtCell q d k j b c m v s p y:ℚ) / debtUnit q := by
  rw [menuNumEq,broadHot,debtCell,payoutCharge,debtUnit]
  simp only [MenuDP.factor,pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (2048:ℚ)^q = 2048^s * 2048^p * 2048^(q-(s+p)) by
    rw [←pow_add,←pow_add,Nat.add_sub_of_le h]]
  have e := powOk
  have f := debtUnitPos q
  unfold debtUnit at f
  have hf : 0 < Send.Sleep.denom q 0 0 := pos_of_mul_pos_right f
    (mul_nonneg (factorOk ..).le (factorOk ..).le)
  field_simp

def debtTotal (q : ℕ) (d : Fin 4) (k j b c : ℕ) (m v : Mask) :=
  ∑ s ∈ range (k-j+1),∑ p ∈ range (q-(k+b)+1),∑ y ∈ range (q+1),
    debtCell q d k j b (min 6 c) m v s p y

theorem debtTotalEq (q : ℕ) (d : Fin 4) (k j b c : ℕ) (m v : Mask)
    (hk : k+b ≤ q) (hj : j ≤ k) :
    max 0 (rough sharedRaw.expand q d k j b c m v) =
    (debtTotal q d k j b c m v:ℚ)/debtUnit q := by
  have e : rough sharedRaw.expand q d k j b c m v =
      (debtTotal q d k j b c m v:ℚ)/debtUnit q := by
    rw [roughSix,debtPrice _ _ _ _ _ _ _ _ hk hj]
    simp only [debtTotal,Nat.cast_sum,sum_div]
    apply sum_congr rfl
    intro s hs
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro y _
    simp only [mem_range] at hs hp
    exact debtCellEq _ _ _ _ _ _ _ _ _ _ _ (by omega)
  rw [e,max_eq_right (div_nonneg (Nat.cast_nonneg _) (debtUnitPos q).le)]

#print axioms debtTotalEq

theorem peakScaled (n : ℕ) (g : ℕ → ℕ) (f : ℕ → ℚ)
    (hf : ∀ t,f t = (g t:ℚ)/((2^500:ℕ):ℚ)) :
    peak n f = ((range (n+1)).sup g:ℕ)/((2^500:ℕ):ℚ) := by
  apply le_antisymm
  · apply max_le (by positivity)
    apply Finset.sup'_le
    intro t ht
    rw [hf t]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.le_sup ht)) (by positivity)
  obtain ⟨t,ht,he⟩ := exists_mem_eq_sup (range (n+1)) (by simp) g
  rw [he,←hf]
  exact peakUpper f (Nat.le_of_lt_succ (mem_range.mp ht))

def frontMax (m : Mask) (l a j : ℕ) :=
  (range (a+1)).sup fun t => Lag.price Bulk.Capped.grid.m (maskSlot m).val (l+a) a t j

def backMax (v : Mask) (j b c : ℕ) :=
  (range (b+1)).sup fun t => Narrow.Carry.finalCeiling WarmCore.Cube16B8.data (j+b) b t c (maskSlot v)

theorem frontMaxEq (m : Mask) (l a j : ℕ) :
    peak a (fun t => Send.midPrice Bulk.Capped.grid.m 7 m l a t j false +
      Send.midPrice Bulk.Capped.grid.m 7 m l a t j true) =
      (frontMax m l a j : ℚ)/((2^500:ℕ):ℚ) := by
  apply peakScaled
  intro t
  simp only [Send.midPrice,←add_div,←Nat.cast_add]
  by_cases h : j=l+a <;> simp [Narrow.Carry.ceiling,Lag.price,h]

theorem backMaxEq (v : Mask) (j b c : ℕ) :
    peak b (fun t => Send.endPrice WarmCore.Cube16B8.data v j b t c) =
      (backMax v j b c : ℚ)/((2^500:ℕ):ℚ) := by
  apply peakScaled
  intro t
  rfl

#print axioms frontMaxEq
#print axioms backMaxEq
