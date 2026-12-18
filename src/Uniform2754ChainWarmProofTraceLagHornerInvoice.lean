import Uniform2754ChainWarmProofTraceLagHornerPrice
import Uniform2754ChainWarmProofTraceLagHornerEnvelope
import Uniform2754ChainWarmProofTraceLagQuote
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


def tariff (q : ℕ) (a : Item) (t : SectionKey) (l : ℕ) :=
  if a.1.1+t.2.1+a.2.2.1+l ≤ q then
    numeratorAt q WarmCore.Cube16B8.data a.1 a.2 (l,t)
  else 0

def intercept (q : ℕ) (a : Item) (t : SectionKey) :=
  (Lag.Horner.anchor (tariff q a t) (domain q a t) : ℚ)/denominatorAt q

def gradient (q : ℕ) (a : Item) (t : SectionKey) :=
  (Lag.Horner.rise (tariff q a t) (domain q a t) : ℚ)/denominatorAt q

theorem validFees (q : ℕ) (a : Item) (t : SectionKey) :
    0 ≤ gradient q a t ∧ gradient q a t ≤ intercept q a t ∧
      ∀ l ∈ range (domain q a t+1),fee q a t l ≤
        intercept q a t + ((2:ℚ)^l-1)*gradient q a t := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (denominatorAtPos _).le,?_,?_⟩
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) (denominatorAtPos _).le
  intro l hl
  have h : fee q a t l = (tariff q a t l:ℚ)/denominatorAt q := by
    unfold fee tariff rateAt
    split <;> simp
  rw [h]
  exact Lag.Horner.scaled _ _ _ (by simpa using hl) _ (denominatorAtPos _)

def rowInvoice (B : WidthBasis i) (d : Fin 4) (cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule)
    (a : Item) (f : Item → SectionKey → ℚ) :=
  if a.1.2.2.1 ∈ Bands.first d then pricedRow B cap Z₁ Z₂ a
    (intercept (i.val+1) a) (gradient (i.val+1) a) (f a) else 0

theorem bulkPricedRow (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (U : Item → ℚ) (f : Item → SectionKey → ℚ)
    (ok₁ : ValidTables (i.val+1) cap 1 d.val (unified T B) Z₁)
    (ok₂ : ValidTables (i.val+1) cap 2 d.val (unified T B) Z₂)
    (h : 5 ≤ i.val+1) (hq : cap ≤ i.val+1) (hl : cap < 26)
    (prices : ∀ a ∈ activeKeys (i.val+1), menuAt (i.val+1) d a ≤ U a)
    (nn : ∀ a ∈ activeKeys (i.val+1),0 ≤ U a)
    (rest : ∀ a ∈ activeKeys (i.val+1), a.1.2.2.1 ∈ Bands.first d →
      ∀ t ∈ sections (i.val+1) a, cap < a.1.1+t.2.1 →
      ∑ k ∈ sectionAt (i.val+1) a t,lagCost T d a k ≤ f a t) :
    jointCost T d ≤ ∑ a ∈ activeKeys (i.val+1), U a * rowInvoice B d cap Z₁ Z₂ a f := by
  apply (keysBound T d h).trans
  apply sum_le_sum
  intro a ha
  refine mul_le_mul (prices _ ha) ?_
    (evalNN T d (Send.Shared.paymentNN _ _ _ _ _)) (nn _ ha)
  unfold rowInvoice
  split
  · next hm =>
    exact rowUpper T B d a cap Z₁ Z₂ _ _ _ ok₁ ok₂ hq hl hm
      (fun t _ _ => validFees _ _ t) (rest _ ha hm)
  next hm =>
    apply (priceMass T d a).trans
    simp [computedMass,supported,hm]

#print axioms bulkPricedRow

theorem pricedLoad (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Fin 4 → Lag.Horner.Schedule)
    (U : Fin 4 → Item → ℚ) (f : Fin 4 → Item → SectionKey → ℚ)
    (ok₁ : ∀ d : Fin 4, ValidTables (i.val+1) cap 1 d.val (unified T B) (Z₁ d))
    (ok₂ : ∀ d : Fin 4, ValidTables (i.val+1) cap 2 d.val (unified T B) (Z₂ d))
    (h : 5 ≤ i.val+1) (hq : cap ≤ i.val+1) (hl : cap < 26)
    (prices : ∀ d a, a ∈ activeKeys (i.val+1) → menuAt (i.val+1) d a ≤ U d a)
    (nn : ∀ d a, a ∈ activeKeys (i.val+1) → 0 ≤ U d a)
    (rest : ∀ d a, a ∈ activeKeys (i.val+1) → a.1.2.2.1 ∈ Bands.first d →
      ∀ t ∈ sections (i.val+1) a, cap < a.1.1+t.2.1 →
      ∑ k ∈ sectionAt (i.val+1) a t,lagCost T d a k ≤ f d a t)
    (values : Fin 4 → ℚ) (fallback x : ℚ)
    (tallies : ∀ d, (∑ a ∈ activeKeys (i.val+1),
      U d a * rowInvoice B d cap (Z₁ d) (Z₂ d) a (f d)) ≤ values d)
    (remaining : withheld T ≤ fallback)
    (bill : (∑ d : Fin 4,values d) + fallback ≤ x) :
    Tight.Witness (2^500) i x := by
  apply assembled T (by omega)
  refine le_trans (add_le_add ?_ remaining) bill
  apply sum_le_sum
  intro d _
  exact (bulkPricedRow T B d cap _ _ _ _ (ok₁ d) (ok₂ d) h hq hl (prices d) (nn d) (rest d)).trans (tallies d)

#print axioms pricedLoad
