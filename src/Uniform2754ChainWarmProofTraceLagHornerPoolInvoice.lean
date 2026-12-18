import Uniform2754ChainWarmProofTraceLagHornerPoolMix
import Uniform2754ChainWarmProofTraceLagHornerInvoice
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


def peakFee (q : ℕ) (a : Item) (t : SectionKey) :=
  ((((range (domain q a t+1)).sup (tariff q a t)):ℕ):ℚ) / denominatorAt q

def excess (T : Frames i) (B : WidthBasis i) (cap : ℕ) (Z : Lag.Horner.Schedule)
    (a : Item) (t : SectionKey) :=
  let amount := poolQuote (i.val+1) cap a.1.1 t.2.1 a.2.2.1 (sectionPrice a t) (unified T B) Z
  scale B a * ((amount:ℚ) * peakFee (i.val+1) a t)

theorem excessPaid (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z : Lag.Horner.Schedule) (a : Item) (t : SectionKey)
    (ok : ValidTables (i.val+1) cap 1 d.val (unified T B) Z)
    (hq : cap ≤ i.val+1) (hl : cap < 26) (hm : a.1.2.2.1 ∈ Bands.first d)
    (ht : t ∈ sections (i.val+1) a) :
    ∑ k ∈ sectionAt (i.val+1) a t,lagCost T d a k ≤ excess T B cap Z a t := by
  apply le_trans (pairBound T B d a t hm (peakFee (i.val+1) a t) 0 ?_)
  · simp only [excess,quotedPair,sub_zero,mul_zero,add_zero]
    apply mul_le_mul_of_nonneg_left _ (scaleNN _ _)
    apply mul_le_mul_of_nonneg_right _ (div_nonneg (Nat.cast_nonneg _) (denominatorAtPos _).le)
    apply Nat.cast_le.mpr
    obtain ⟨⟨l,v⟩,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨_,hs,_,_⟩ := (mem_filter.mp hv).2.1
    change a.1.1+v.2.1+a.2.2.1+l ≤ i.val+1 at hs
    exact poolQuoteBound v.2.1 v.2.2 d.val a.2.2.1 (sectionPrice a v) _ _ ok hq hl
      (by omega) (by omega)
  intro l hl
  rw [mul_zero,add_zero]
  have h : fee (i.val+1) a t l = (tariff (i.val+1) a t l:ℚ)/denominatorAt (i.val+1) := by
    unfold fee tariff rateAt
    split <;> simp
  rw [h]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.le_sup (f:=tariff _ a t) hl))
    (denominatorAtPos _).le

#print axioms excessPaid

theorem pooledLoad (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Fin 4 → Lag.Horner.Schedule)
    (U : Fin 4 → Item → ℚ)
    (ok₁ : ∀ d : Fin 4, ValidTables (i.val+1) cap 1 d.val (unified T B) (Z₁ d))
    (ok₂ : ∀ d : Fin 4, ValidTables (i.val+1) cap 2 d.val (unified T B) (Z₂ d))
    (h : 5 ≤ i.val+1) (hq : cap ≤ i.val+1) (hl : cap < 26)
    (prices : ∀ d a, a ∈ activeKeys (i.val+1) → menuAt (i.val+1) d a ≤ U d a)
    (nn : ∀ d a, a ∈ activeKeys (i.val+1) → 0 ≤ U d a)
    (values : Fin 4 → ℚ) (fallback x : ℚ)
    (tallies : ∀ d, (∑ a ∈ activeKeys (i.val+1),
      U d a * rowInvoice B d cap (Z₁ d) (Z₂ d) a (excess T B cap (Z₁ d))) ≤ values d)
    (remaining : withheld T ≤ fallback)
    (bill : (∑ d : Fin 4,values d) + fallback ≤ x) :
    Tight.Witness (2^500) i x := by
  refine pricedLoad T B cap Z₁ Z₂ U (fun d => excess T B cap (Z₁ d))
    ok₁ ok₂ h hq hl prices nn ?_ values fallback x tallies remaining bill
  intro d a _ hm t ht _
  exact excessPaid T B d cap _ a t (ok₁ d) hq hl hm ht

#print axioms pooledLoad

theorem menuPositive (q : ℕ) (d : Fin 4) (a : Item) : 0 ≤ menuAt q d a := by
  unfold menuAt Send.Shared.price Send.Ticket.cost
  apply sum_nonneg
  intro b _
  apply sum_nonneg
  intro r _
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (factorOk ..).le (factorOk ..).le)

def amountDue (T : Frames i) (B : WidthBasis i) (cap : ℕ) (d : Fin 4)
    (Z₁ Z₂ : Lag.Horner.Schedule) :=
  ∑ a ∈ activeKeys (i.val+1),menuAt (i.val+1) d a *
    rowInvoice B d cap Z₁ Z₂ a (excess T B cap Z₁)

theorem exactLoad (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Fin 4 → Lag.Horner.Schedule)
    (ok₁ : ∀ d : Fin 4, ValidTables (i.val+1) cap 1 d.val (unified T B) (Z₁ d))
    (ok₂ : ∀ d : Fin 4, ValidTables (i.val+1) cap 2 d.val (unified T B) (Z₂ d))
    (h : 5 ≤ i.val+1) (hq : cap ≤ i.val+1) (hl : cap < 26)
    (values : Fin 4 → ℚ) (fallback x : ℚ)
    (tallies : ∀ d,amountDue T B cap d (Z₁ d) (Z₂ d) ≤ values d)
    (remaining : withheld T ≤ fallback)
    (bill : (∑ d : Fin 4,values d) + fallback ≤ x) :
    Tight.Witness (2^500) i x :=
  pooledLoad T B cap Z₁ Z₂ (menuAt (i.val+1)) ok₁ ok₂ h hq hl
    (fun _ _ _ => le_rfl) (fun d a _ => menuPositive _ d a) values fallback x tallies remaining bill

#print axioms exactLoad
