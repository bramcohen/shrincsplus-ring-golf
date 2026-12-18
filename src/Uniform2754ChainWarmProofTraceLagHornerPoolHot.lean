import Uniform2754ChainWarmProofTraceLagHornerPoolInvoice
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


theorem advanceHot (v : ℕ) (hv : v ≤ 8) (g : ℕ → ℕ) (r n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ j, f j ≤ Send.Sleep.advance 8 g r j) (j : ℕ) :
    Send.Sleep.advance v f n j ≤ Send.Sleep.advance 8 g (r+n) j := by
  induction n generalizing j with
  | zero => exact hf _
  | succ n ih =>
    rw [←Nat.add_assoc,Send.Sleep.advance,Send.Sleep.advance]
    unfold Send.Sleep.step
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (ih j)) (Nat.mul_le_mul hv (ih (j+1)))

theorem allHot (Q l m t c j : ℕ) :
    Send.Sleep.rounded Q l m t c j ≤ Send.Sleep.rounded Q 0 0 (l+m+t) c j := by
  rw [Send.Sleep.rounded,Send.Sleep.rounded,tabulateEq,tabulateEq,Nat.zero_add]
  apply Nat.mul_le_mul_right
  change readings l m t c j ≤ readings 0 0 (l+m+t) c j
  exact advanceHot 8 le_rfl (Send.Sleep.initial c) (l+m) t _
    (advanceHot 4 (by decide) (Send.Sleep.initial c) l m _
      (by intro y;simpa only [Nat.zero_add] using
        advanceHot 1 (by decide) (Send.Sleep.initial c) 0 l (Send.Sleep.initial c) (fun _ => le_rfl) y)) j

def hot (q : ℕ) (x : Send.Shared.Index) (c : ℕ) :=
  Send.Sleep.rounded q 0 0 (q-(c+x.1+x.2.1)) c x.2.2

theorem thermalHot (q k : ℕ) (x : Send.Shared.Index) (t : SectionKey) (l c : ℕ)
    (hk : k+t.2.1+x.2.1+l ≤ q) (hs : x.1+t.1 ≤ k) (hc : c ≤ t.1+t.2.1) :
    thermal q k x (l,t) c ≤ hot q x c := by
  unfold thermal hot
  dsimp only
  apply (allHot ..).trans
  rw [show q-(k+t.2.1)-l-x.2.1+(k-t.1-x.1+l)+(t.1+t.2.1-c) =
    q-(c+x.1+x.2.1) by omega]

#print axioms thermalHot

def broad (q : ℕ) (a : Item) (t : SectionKey) :=
  (a.1.1-t.1).descFactorial a.2.1 *
    ∑ c ∈ range 7, paidNat (ticketAt (0,t)) WarmCore.Cube16B8.data a.1.2.2.2 c * hot q a.2 c

theorem broadPaid (q : ℕ) (a : Item) (t : SectionKey) (l : ℕ)
    (hs : a.2.1+t.1 ≤ a.1.1) : tariff q a t l ≤ broad q a t := by
  unfold tariff
  split
  · next hk =>
    unfold numeratorAt broad
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro c _
    by_cases hc : c ≤ t.1+t.2.1
    · exact Nat.mul_le_mul_left _ (thermalHot _ _ _ _ _ _ hk hs hc)
    have zero : paidNat (ticketAt (l,t)) WarmCore.Cube16B8.data a.1.2.2.2 c = 0 := by
      unfold paidNat
      apply sum_eq_zero
      intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      have h : j < t.1+t.2.1+1 := mem_range.mp hj
      omega
    rw [zero,zero_mul]
    exact Nat.zero_le _
  exact Nat.zero_le _

theorem peakPaid (q : ℕ) (a : Item) (t : SectionKey) (hs : a.2.1+t.1 ≤ a.1.1) :
    peakFee q a t ≤ (broad q a t:ℚ) / denominatorAt q := by
  apply div_le_div_of_nonneg_right _ (denominatorAtPos _).le
  exact Nat.cast_le.mpr (Finset.sup_le fun l _ => broadPaid q a t l hs)

#print axioms peakPaid
