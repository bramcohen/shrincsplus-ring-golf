import Uniform2754ChainWarmProofTraceLagPair
import Uniform2754ChainWarmProofTraceLagHornerMix
import Uniform2754ChainWarmProofTraceLagHornerApplyEq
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

def sectionPrice (a : Item) (t : SectionKey) : Lag.PriceBook :=
  fun n j => Lag.price Bulk.Capped.grid.m (maskSlot a.1.2.2.1).val a.1.1 n j t.1

def sectionProjection (q cap : ℕ) (a : Item) (t : SectionKey) (Z : Lag.Horner.Schedule) :=
  Lag.Horner.applyPrices q cap a.1.1 t.2.1 t.2.2 a.2.2.1 (sectionPrice a t) Z

theorem usePrice (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (t : SectionKey)
    (cap y : ℕ) (Z : Lag.Horner.Schedule)
    (ok : ValidTables (i.val+1) cap y d.val (unified T B) Z)
    (hq : cap ≤ i.val+1) (hl : cap < 26) (hc : a.1.1+t.2.1 ≤ cap)
    (ha : t.2.2 ≤ t.2.1) (hp : a.2.2.1 ≤ domain (i.val+1) a t) :
    projected T B d a t y ≤ sectionProjection (i.val+1) cap a t Z := by
  unfold domain at hp
  rw [sectionProjection,Lag.Horner.action _ _ _ _ _ _ _ _ (by omega)]
  exact Send.Sleep.tableUpper _ _ _ _ _ _ _ _ _ (sectionPrice a t) Z ok hq hl hc ha hp

def invoicePair (B : WidthBasis i) (a : Item) (z m : ℚ) (first second : ℕ) :=
  scale B a * ((first:ℚ)*(z-m)+(second:ℚ)*m)

theorem payPair (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (t : SectionKey)
    (z m : ℚ) (first second : ℕ)
    (h₁ : projected T B d a t 1 ≤ first) (h₂ : projected T B d a t 2 ≤ second)
    (hz : m ≤ z) (hm : 0 ≤ m) :
    quotedPair T B d a t z m ≤ invoicePair B a z m first second := by
  unfold quotedPair invoicePair
  apply mul_le_mul_of_nonneg_left _ (scaleNN _ _)
  exact add_le_add
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₁) (sub_nonneg.mpr hz))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h₂) hm)

#print axioms usePrice
#print axioms payPair

def predicted (B : WidthBasis i) (cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule)
    (a : Item) (t : SectionKey) (z m : ℚ) :=
  invoicePair B a z m (sectionProjection (i.val+1) cap a t Z₁)
    (sectionProjection (i.val+1) cap a t Z₂)

theorem paySection (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (t : SectionKey)
    (cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (z m : ℚ)
    (ok₁ : ValidTables (i.val+1) cap 1 d.val (unified T B) Z₁)
    (ok₂ : ValidTables (i.val+1) cap 2 d.val (unified T B) Z₂)
    (hq : cap ≤ i.val+1) (hl : cap < 26) (hc : a.1.1+t.2.1 ≤ cap)
    (ht : t ∈ sections (i.val+1) a)
    (hz : m ≤ z) (hm : 0 ≤ m) :
    quotedPair T B d a t z m ≤ predicted B cap Z₁ Z₂ a t z m := by
  obtain ⟨⟨l,v⟩,hv,rfl⟩ := mem_image.mp ht
  obtain ⟨_,hs,ha,_⟩ := (mem_filter.mp hv).2.1
  change a.1.1+v.2.1+a.2.2.1+l ≤ i.val+1 at hs
  have hp : a.2.2.1 ≤ domain (i.val+1) a v := by unfold domain;omega
  exact payPair _ _ _ _ _ _ _ _ _
    (usePrice _ _ _ _ _ _ _ _ ok₁ hq hl hc ha hp)
    (usePrice _ _ _ _ _ _ _ _ ok₂ hq hl hc ha hp) hz hm

def pricedRow (B : WidthBasis i) (cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule)
    (a : Item) (z m f : SectionKey → ℚ) :=
  ∑ t ∈ sections (i.val+1) a, if a.1.1+t.2.1 ≤ cap then
    predicted B cap Z₁ Z₂ a t (z t) (m t) else f t

theorem rowUpper (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item)
    (cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (z m f : SectionKey → ℚ)
    (ok₁ : ValidTables (i.val+1) cap 1 d.val (unified T B) Z₁)
    (ok₂ : ValidTables (i.val+1) cap 2 d.val (unified T B) Z₂)
    (hq : cap ≤ i.val+1) (hl : cap < 26) (hm : a.1.2.2.1 ∈ Bands.first d)
    (envelope : ∀ t ∈ sections (i.val+1) a, a.1.1+t.2.1 ≤ cap →
      0 ≤ m t ∧ m t ≤ z t ∧ ∀ l ∈ range (domain (i.val+1) a t+1),
        fee (i.val+1) a t l ≤ z t+((2:ℚ)^l-1)*m t)
    (rest : ∀ t ∈ sections (i.val+1) a, cap < a.1.1+t.2.1 →
      ∑ k ∈ sectionAt (i.val+1) a t,lagCost T d a k ≤ f t) :
    massAt T d a ≤ pricedRow B cap Z₁ Z₂ a z m f := by
  apply (blendBound T B d a cap z m f hm (fun t ht hc => (envelope t ht hc).2.2) rest).trans
  apply sum_le_sum
  intro t ht
  unfold blendPrice
  split
  · next hc =>
    obtain ⟨h₁,h₂,_⟩ := envelope t ht hc
    exact paySection T B d a t cap Z₁ Z₂ _ _ ok₁ ok₂ hq hl hc ht h₂ h₁
  · exact le_rfl

#print axioms rowUpper
