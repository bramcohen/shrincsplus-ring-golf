import Uniform2754ChainWarmProofTraceLagHornerDebtInvoice
import Uniform2754ChainWarmProofTraceLagHornerContract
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

def complete (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) :=
  contracted T B d cap Z₁ Z₂ + withheldNat T B d

theorem completeLoad (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Fin 4 → Lag.Horner.Schedule)
    (ok₁ : ∀ d : Fin 4, ValidTables (i.val+1) cap 1 d.val (unified T B) (Z₁ d))
    (ok₂ : ∀ d : Fin 4, ValidTables (i.val+1) cap 2 d.val (unified T B) (Z₂ d))
    (h : 5 ≤ i.val+1) (hq : cap ≤ i.val+1) (hl : cap < 26)
    (values : Fin 4 → ℕ) (x : ℚ)
    (tallies : ∀ d,complete T B d cap (Z₁ d) (Z₂ d) ≤ values d)
    (bill : entryRate B * ((∑ d,values d:ℕ):ℚ) ≤ x) :
    Tight.Witness (2^500) i x := by
  refine naturalLoad T B cap Z₁ Z₂ ok₁ ok₂ h hq hl
    (fun d => contracted T B d cap (Z₁ d) (Z₂ d)) (withheld T) x
    (fun d => contractBound _ _ _ _ _ _ h) le_rfl ?_
  rw [remainderEq T B,←sum_add_distrib]
  apply le_trans _ bill
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro d _
  rw [←mul_add,←Nat.cast_add]
  apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (tallies d))
  unfold entryRate
  have hb := B.nn
  have h₁ := factorOk (i.val+1) 0
  have h₂ := factorOk (i.val+1) (i.val+1)
  have h₃ := denominatorAtPos (i.val+1)
  positivity

#print axioms completeLoad
