import Uniform2754ChainWarmProofTraceLagHornerDebtAlign
import Uniform2754ChainWarmProofTraceLagHornerConclude
import Uniform2754ChainWarmProofTraceLagHornerMenuQ8Cell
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


namespace EightMenu
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000
open Forward.RoundedRates.Direct.Inverse.Frames
open Forward.RoundedRates
open Forward.RoundedRates.Direct.Inverse
open WarmCore.Intake.Light
open Lag.Horner.Choice.Pool (payout)

def Good : Prop :=
  (∀ d,∀ m ∈ Bands.first d, Front d m) ∧
  (∀ v,∀ n ≤ 8, Back (lateClass v (Send.Sleep.capAt 8 n)) v)

def amount (m v : Mask) (x : Send.Shared.Index) :=
  upperMask m.card (key v) x.1 x.2.1 x.2.2 * x.2.1.factorial * 2048^(8-(x.1+x.2.1))

theorem menuEntry (h : Good) (d : Fin 4) (m v : Mask) (k j b : ℕ) (x : Send.Shared.Index)
    (hm : m ∈ Bands.first d) (hx : x ∈ Forward.RoundedRates.Direct.Inverse.Frames.compactList 8 k) (hk : k ≤ 8) (hj : j+b ≤ 8) :
    Forward.RoundedRates.Direct.Inverse.Frames.panelFee 8 d (panelMask 8 m v k j b x) ≤ amount m v x := by
  obtain ⟨s,p,y⟩ := x
  simp only [Forward.RoundedRates.Direct.Inverse.Frames.compactList,mem_filter,mem_product,mem_range] at hx
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((menuCap
    (show k+p ≤ 8 by omega) (show s ≤ k by omega) (h.1 d m hm) (h.2 v (j+b) hj)).trans (maskLe ..)))

abbrev Q8 := (7:Fin 28)
def bill (T : Frames Q8) (B : Forward.RoundedRates.Direct.Inverse.Frames.WidthBasis Q8) (cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule)
    (k : ℕ) (m v : Mask) (x : Send.Shared.Index) (j b : ℕ) :=
  combinedPart T B cap Z₁ Z₂ (panelMask 8 m v k j b x) j b +
    if k+b+x.2.1 ≤ 8 then firstDebt 8 (Forward.RoundedRates.Direct.Inverse.Frames.discarded T B) m k j * payout (8-k) 2 b *
      debtWeight 8 v k j b x else 0

def invoice (T : Frames Q8) (B : Forward.RoundedRates.Direct.Inverse.Frames.WidthBasis Q8) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) :=
  ∑ k ∈ range 9,∑ x ∈ Forward.RoundedRates.Direct.Inverse.Frames.choices 8 d k,amount x.1 x.2.1 x.2.2 *
    ∑ j ∈ range (k-x.2.2.1+1),∑ b ∈ range (8-k+1),
      bill T B cap Z₁ Z₂ k x.1 x.2.1 x.2.2 j b

private theorem cutRange8 (n m : ℕ) (h : m ≤ n) (f : ℕ → ℕ) :
    ∑ a ∈ range m,f a = ∑ a ∈ range n,if a < m then f a else 0 := by
  rw [←sum_filter,show (range n).filter (fun a => a < m) = range m by
    ext a; simp only [mem_filter,mem_range]; omega]

theorem capBound (h : Good) (T : Frames Q8) (B : Forward.RoundedRates.Direct.Inverse.Frames.WidthBasis Q8) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) :
    Forward.RoundedRates.Direct.Inverse.Frames.complete T B d cap Z₁ Z₂ ≤ invoice T B d cap Z₁ Z₂ := by
  rw [Forward.RoundedRates.Direct.Inverse.Frames.complete,withheldEq,deferEq]
  simp only [Forward.RoundedRates.Direct.Inverse.Frames.contracted,Forward.RoundedRates.Direct.Inverse.Frames.deferred,invoice,show Q8.val+1=8 by rfl,←sum_add_distrib]
  apply sum_le_sum
  intro k hk
  rw [mem_range] at hk
  apply sum_le_sum
  rintro ⟨m,v,x⟩ hx
  obtain ⟨hm,hv,hx⟩ := (show m ∈ Bands.first d ∧ v ∈ (univ : Finset Mask) ∧ x ∈ Forward.RoundedRates.Direct.Inverse.Frames.compactList 8 k by
    simpa only [Forward.RoundedRates.Direct.Inverse.Frames.choices,mem_product] using hx)
  have hs : x.1 ≤ k := by
    simp only [Forward.RoundedRates.Direct.Inverse.Frames.compactList,mem_filter,mem_product,mem_range] at hx
    omega
  dsimp only
  rw [show min 26 (8-k+1) = 8-k+1 by omega,mul_sum,
    cutRange8 (k+1) (k-x.1+1) (by omega),cutRange8 (k+1) (k-x.1+1) (by omega),←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  rw [mem_range] at hj
  split
  · rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro b hb
    rw [mem_range] at hb
    have he := menuEntry h d m v k j b x hm hx (by omega) (by omega)
    apply le_trans _ (Nat.mul_le_mul_right _ he)
    simp only [activeBill,show Q8.val+1=8 by rfl,bill,claimed,if_pos (show b<26 by omega),
      show x.1+j ≤ k by omega,and_true,panelMask]
    split <;> exact le_of_eq (by ring)
  simp [claimed,show ¬x.1+j ≤ k by omega]

#print axioms capBound
