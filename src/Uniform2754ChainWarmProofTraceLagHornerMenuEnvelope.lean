import Uniform2754ChainWarmProofTraceLagHornerInvoiceNat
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

def raisedMenu (q p y s : ℕ) (F G : Bool → ℕ → ℕ → ℕ) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    ∑ r ∈ range (p+1), sparseCell q p y s r b (F b.high) (G b.high)

theorem raisedCell {p q y s r : ℕ} (b : Region) (F G A D : ℕ → ℕ → ℕ)
    (hf : ∀ a ≤ p,∀ h ≤ a,F a h ≤ A a h)
    (hg : ∀ e ≤ p+s,s ≤ e → ∀ j ≤ e,G e j ≤ D e j) :
    sparseCell q p y s r b F G ≤ sparseCell q p y s r b A D := by
  simp only [sparseCell,Tight.loopEq]
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro h hh
  have := mem_range.mp hh
  split
  · apply Nat.mul_le_mul
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hf _ (by omega) _ (by omega)))
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hg _ (by omega) (by omega) _ (by omega)))
  exact le_rfl

theorem menuMajor (q : ℕ) (d : Fin 4) (a : Item) (F G : Bool → ℕ → ℕ → ℕ)
    (hp : a.2.2.1 ≤ q)
    (hf : ∀ b,∀ z ≤ a.2.2.1,∀ h ≤ z,
      frontRow q d a.1.1 a.1.2.2.1 b z h ≤ F b z h)
    (hg : ∀ b,∀ e ≤ a.2.2.1+a.2.1,a.2.1 ≤ e → ∀ j ≤ e,
      backRow q (lateClass a.1.2.2.2 a.1.2.1) a.1.2.2.2 b a.2.1 e j ≤ G b e j) :
    menuNat q d a ≤ raisedMenu q a.2.2.1 a.2.2.2 a.2.1 F G := by
  apply sum_le_sum
  intro b _
  apply le_trans (sum_le_sum fun r _ => raisedCell (p:=a.2.2.1) (r:=r) (b:=b) _ _ _ _ (hf b.high) (hg b.high))
  apply le_of_eq
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hp))
  intro r _ hr
  simp only [sparseCell,Tight.loopEq]
  apply sum_eq_zero
  intro t _
  apply sum_eq_zero
  intro h hh
  simp only [mem_range] at hr hh
  rw [if_neg (by omega)]

#print axioms menuMajor
