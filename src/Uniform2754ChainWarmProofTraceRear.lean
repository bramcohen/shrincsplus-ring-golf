import Uniform2754ChainWarmProofTraceSleepInt
import Uniform2754ChainWarmProofCellPackets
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

namespace Forward.RoundedRates.Send
namespace Sleep
open Assignment

def rear (start q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ) :=
  let f := fun x : Fin 12 × Mask => finalRows q x.1.val x.2 big e s j
  if start ≤ s ∨ (13 ≤ q ∧ (big ∨ 4 ≤ s)) then
    ceilingOn (fun x : Fin 12 × Mask =>
      PhysicalSum.ChainRim.PackedRow.MenuDP.allowed q (x.1.val,x.2))
      (fun x => lastKey (x.1.val,x.2)) (⟨n%12,by omega⟩,v) f
  else finalRows q n v big e s j

theorem rearLe (start q n : ℕ) (v : Mask) (big : Bool) (s e j : ℕ)
    (hn : n ≤ min 11 q) (z : ¬isolated v → n=0) :
    backRow q n v big s e j ≤ rear start q n v big s e j := by
  unfold rear backRow
  dsimp only
  by_cases h : 13 ≤ q ∧ (big = true ∨ 4 ≤ s)
  · rw [if_pos h,if_pos (Or.inr h)]
  rw [if_neg h]
  split
  · have nn : n%12=n := Nat.mod_eq_of_lt (by omega)
    rw [show (⟨n%12, by omega⟩ : Fin 12) = ⟨n,by omega⟩ from Fin.ext nn]
    exact ceilingOn_le (eligible:=fun x : Fin 12 × Mask =>
      PhysicalSum.ChainRim.PackedRow.MenuDP.allowed q (x.1.val,x.2))
      (a:=(⟨n,by omega⟩,v)) ⟨hn,z⟩ (fun x => lastKey (x.1.val,x.2)) (fun x => finalRows q x.1.val x.2 big e s j)
  exact le_rfl

def upperCost (start q : ℕ) (d : Fin 4) (count lim : ℕ) (m w : Mask) (s p y : ℕ) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range (q+1),
    (sparseCell q p y s r b (frontRow q d count m b.high)
      (rear start q (lateClass w lim) w b.high s) : ℚ) / (Ticket.norm q 0 * Ticket.norm q s)

theorem upperCostLe (start q : ℕ) (d : Fin 4) (count lim : ℕ) (m w : Mask) (s p y : ℕ)
    (hl : lim ≤ q) (hs : p+s ≤ q) (hy : y ≤ q) :
    Ticket.cost q d count lim m w s p y ≤ upperCost start q d count lim m w s p y := by
  unfold Ticket.cost upperCost
  apply sum_le_sum
  intro b _
  apply sum_le_sum
  intro r _
  unfold Ticket.term
  apply div_le_div_of_nonneg_right _ (mul_nonneg (factorOk ..).le (factorOk ..).le)
  apply Nat.cast_le.mpr
  rw [←sparseEq hs hy,←sparseEq hs hy]
  apply Billed.cellMono (fun _ _ _ _ _ => le_rfl)
  intro e _ j _ _
  apply rearLe
  · unfold lateClass
    split <;> omega
  intro h
  simp [lateClass,h]

#print axioms upperCostLe
