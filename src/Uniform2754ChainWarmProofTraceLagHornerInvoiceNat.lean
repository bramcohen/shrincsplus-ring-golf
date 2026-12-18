import Uniform2754ChainWarmProofTraceLagHornerPoolHot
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


def menuNat (q : ℕ) (d : Fin 4) (a : Item) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    ∑ r ∈ range (q+1), sparseCell q a.2.2.1 a.2.2.2 a.2.1 r b
      (frontRow q d a.1.1 a.1.2.2.1 b.high)
      (backRow q (lateClass a.1.2.2.2 a.1.2.1) a.1.2.2.2 b.high a.2.1)

theorem menuNumEq (q : ℕ) (d : Fin 4) (a : Item) :
    menuAt q d a = (menuNat q d a:ℚ)/(MenuDP.factor q 0 * MenuDP.factor q a.2.1) := by
  simp only [menuAt,Send.Shared.price,Send.Ticket.cost,Send.Ticket.term,Send.Ticket.norm,
    menuNat,Nat.cast_sum,sum_div]

def normalPart (q cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) (t : SectionKey) :=
  let v := tariff q a t
  let m := Lag.Horner.rise v (domain q a t)
  let z := Lag.Horner.anchor v (domain q a t)
  sectionProjection q cap a t Z₁ * (z-m) + sectionProjection q cap a t Z₂ * m

def coarsePart (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z : Lag.Horner.Schedule) (a : Item) (t : SectionKey) :=
  poolQuote (i.val+1) cap a.1.1 t.2.1 a.2.2.1 (sectionPrice a t) (unified T B) Z *
    broad (i.val+1) a t

theorem normalPartEq (B : WidthBasis i) (cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule)
    (a : Item) (t : SectionKey) :
    predicted B cap Z₁ Z₂ a t (intercept (i.val+1) a t) (gradient (i.val+1) a t) =
      scale B a * ((normalPart (i.val+1) cap Z₁ Z₂ a t:ℚ) / denominatorAt (i.val+1)) := by
  simp only [predicted,invoicePair,intercept,gradient,normalPart,Nat.cast_add,Nat.cast_mul,
    Nat.cast_sub (show Lag.Horner.rise (tariff (i.val+1) a t) (domain (i.val+1) a t) ≤
      Lag.Horner.anchor (tariff (i.val+1) a t) (domain (i.val+1) a t) from le_max_right _ _)]
  ring

theorem coarsePartBound (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z : Lag.Horner.Schedule) (a : Item) (t : SectionKey)
    (hs : a.2.1+t.1 ≤ a.1.1) :
    excess T B cap Z a t ≤
      scale B a * ((coarsePart T B cap Z a t:ℚ) / denominatorAt (i.val+1)) := by
  simp only [excess,coarsePart,Nat.cast_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (peakPaid _ a t hs)
    (Nat.cast_nonneg _)) (scaleNN _ _)

def rowTotal (T : Frames i) (B : WidthBasis i) (cap : ℕ) (Z₁ Z₂ : Lag.Horner.Schedule)
    (a : Item) :=
  ∑ t ∈ sections (i.val+1) a,
    if a.1.1+t.2.1 ≤ cap then normalPart (i.val+1) cap Z₁ Z₂ a t else coarsePart T B cap Z₁ a t

theorem rowTotalBound (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) :
    pricedRow B cap Z₁ Z₂ a (intercept (i.val+1) a) (gradient (i.val+1) a)
      (excess T B cap Z₁ a) ≤
      scale B a * ((rowTotal T B cap Z₁ Z₂ a:ℚ) / denominatorAt (i.val+1)) := by
  simp only [pricedRow,rowTotal,Nat.cast_sum,sum_div,mul_sum]
  apply sum_le_sum
  intro t ht
  split
  · exact (normalPartEq ..).le
  obtain ⟨⟨l,v⟩,hv,rfl⟩ := mem_image.mp ht
  exact coarsePartBound _ _ _ _ _ _ (mem_filter.mp hv).2.2

def entryTotal (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) :=
  if a.1.2.2.1 ∈ Bands.first d then
    menuNat (i.val+1) d a * a.2.2.1.factorial * 2048^(i.val+1-(a.2.1+a.2.2.1)) *
      rowTotal T B cap Z₁ Z₂ a
  else 0

def entryRate (B : WidthBasis i) :=
  B.rate / ((2^192:ℕ):ℚ) / ((2^500:ℕ):ℚ) / denominatorAt (i.val+1) /
    (MenuDP.factor (i.val+1) 0 * MenuDP.factor (i.val+1) (i.val+1))

theorem entryBound (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (a : Item) (ha : a ∈ activeKeys (i.val+1)) :
    menuAt (i.val+1) d a *
      rowInvoice B d cap Z₁ Z₂ a (excess T B cap Z₁) ≤
    entryRate B * (entryTotal T B d cap Z₁ Z₂ a:ℚ) := by
  have legal := (mem_filter.mp (mem_filter.mp ha).2).2.1
  unfold Send.Shared.legalCell at legal
  unfold rowInvoice entryTotal
  split
  · apply le_trans (mul_le_mul_of_nonneg_left (rowTotalBound ..) (menuPositive ..))
    have e : (2048:ℚ)^(i.val+1) =
        2048^a.2.1*2048^a.2.2.1*2048^(i.val+1-(a.2.1+a.2.2.1)) := by
      rw [←pow_add,←pow_add,show a.2.1+a.2.2.1+(i.val+1-(a.2.1+a.2.2.1))=i.val+1 by omega]
    rw [menuNumEq,scale,turnRate,entryRate]
    simp only [MenuDP.factor,pow_zero,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [e]
    have h := powOk
    have hd := denominatorAtPos (i.val+1)
    apply le_of_eq
    field_simp
  · simp

#print axioms entryBound

def subtotalNat (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) :=
  ∑ a ∈ activeKeys (i.val+1), entryTotal T B d cap Z₁ Z₂ a

theorem subtotalBound (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) :
    amountDue T B cap d Z₁ Z₂ ≤ entryRate B * (subtotalNat T B d cap Z₁ Z₂:ℚ) := by
  rw [amountDue,subtotalNat,Nat.cast_sum,mul_sum]
  exact sum_le_sum (fun a ha => entryBound T B d cap Z₁ Z₂ a ha)

theorem naturalLoad (T : Frames i) (B : WidthBasis i) (cap : ℕ)
    (Z₁ Z₂ : Fin 4 → Lag.Horner.Schedule)
    (ok₁ : ∀ d : Fin 4, ValidTables (i.val+1) cap 1 d.val (unified T B) (Z₁ d))
    (ok₂ : ∀ d : Fin 4, ValidTables (i.val+1) cap 2 d.val (unified T B) (Z₂ d))
    (h : 5 ≤ i.val+1) (hq : cap ≤ i.val+1) (hl : cap < 26)
    (values : Fin 4 → ℕ) (fallback x : ℚ)
    (tallies : ∀ d,subtotalNat T B d cap (Z₁ d) (Z₂ d) ≤ values d)
    (remaining : withheld T ≤ fallback)
    (bill : (∑ d : Fin 4,entryRate B * (values d:ℚ)) + fallback ≤ x) :
    Tight.Witness (2^500) i x := by
  refine exactLoad T B cap Z₁ Z₂ ok₁ ok₂ h hq hl (fun d => entryRate B * (values d:ℚ))
    fallback x ?_ remaining bill
  intro d
  apply le_trans (subtotalBound ..)
  apply mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (tallies d))
  unfold entryRate
  have hb := B.nn
  have h₁ := factorOk (i.val+1) 0
  have h₂ := factorOk (i.val+1) (i.val+1)
  have h₃ := denominatorAtPos (i.val+1)
  positivity

#print axioms naturalLoad
