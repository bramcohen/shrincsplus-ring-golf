import Uniform2754ChainWarmProofTraceLagHornerPanelProof
import Uniform2754ChainWarmProofTraceLagHornerThermal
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


open Lag.Horner.Panel (readBand priceBand totalBand)
open WarmCore.Token (accumulate)

private theorem accPanel (f : ℕ → ℕ) (n : ℕ) : accumulate f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate,ih,sum_range_succ]

theorem panelPay (E : WarmCore.Cube) (v : Mask) (j b h c : ℕ) (hc : c < 7) :
    Lag.Horner.Panel.bill E j b h (maskSlot v).val c =
      paidNat (ticketAt (0,j,b,h)) E v c := by
  simp only [paidNat,ticketAt,Narrow.Carry.finalCeiling,sum_filter,Lag.Horner.Panel.bill]
  by_cases h₀ : c < 6
  · rw [if_pos h₀]
    by_cases hs : c ≤ j+b
    · rw [if_pos hs,sum_eq_single_of_mem c (mem_range.mpr (by omega)),
        if_pos (by omega : min 6 c = c)]
      intro i _ hne
      rw [if_neg (by omega)]
    rw [if_neg hs]
    symm
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    rw [if_neg (by omega)]
  rw [if_neg h₀,accPanel]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | rfl | omega

def packedAmount (q cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) (j b : ℕ) (second : Bool) :=
  priceBand q cap a.1.1 j b a.2.2.1 (maskSlot a.1.2.2.1).val
    Bulk.Capped.grid.m WarmCore.Cube16B8.data Z₁ Z₂ second

def packedSafe (q cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) (j b : ℕ) :=
  totalBand q cap a.1.1 j b a.2.2.1 (maskSlot a.1.2.2.1).val
    Bulk.Capped.grid.m WarmCore.Cube16B8.data Z₁ Z₂ < 2^1472

theorem packCostEq (q cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) (j b c : ℕ)
    (hs : packedSafe q cap Z₁ Z₂ a j b) (hc : c < 7) :
    packCost q cap Z₁ Z₂ a j b c =
      let w := (maskSlot a.1.2.2.2).val
      let g := signal q a.1.1 j b a.2 c
      readBand (packedAmount q cap Z₁ Z₂ a j b false) w c * Lag.Horner.anchor g (q-(a.1.1+b)) +
      readBand (packedAmount q cap Z₁ Z₂ a j b true) w c * Lag.Horner.rise g (q-(a.1.1+b)) := by
  dsimp only [packedAmount]
  rw [Lag.Horner.Panel.panelRead _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs (maskSlot _).isLt hc,
      Lag.Horner.Panel.panelRead _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs (maskSlot _).isLt hc]
  simp only [panelPay _ _ _ _ _ _ hc]
  rfl

#print axioms packCostEq
