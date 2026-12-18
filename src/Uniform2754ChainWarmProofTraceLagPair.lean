import Uniform2754ChainWarmProofTraceLagFuse
import Uniform2754ChainWarmProofTraceLagMomentEq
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

abbrev SectionKey := ℕ × ℕ × ℕ
def domain (q : ℕ) (a : Item) (t : SectionKey) := q-(a.1.1+t.2.1)
def sectionAt (q : ℕ) (a : Item) (t : SectionKey) :=
  (neededLag q a).filter (fun k => k.2 = t)

theorem sectionEmbed (q : ℕ) (a : Item) (t : SectionKey) :
    sectionAt q a t ⊆ (range (domain q a t+1)).image (fun l => (l,t)) := by
  intro k hk
  obtain ⟨h,rfl⟩ := mem_filter.mp hk
  have hq := (mem_filter.mp h).2.1.2.1
  refine mem_image.mpr ⟨k.1,mem_range.mpr ?_,rfl⟩
  unfold domain
  omega

def scale (B : WidthBasis i) (a : Item) :=
  B.rate / ((2^192:ℕ):ℚ) * turnRate a.2.2.1

theorem scaleNN (B : WidthBasis i) (a : Item) : 0 ≤ scale B a :=
  mul_nonneg (div_nonneg B.nn (by positivity)) (turnRateNN _)

def source (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (t : SectionKey) (l : ℕ) :=
  Lag.cost Bulk.Capped.grid.m (i.val+1) d.val (maskSlot a.1.2.2.1).val a.1.1 a.2.2.1 l
    t.1 t.2.1 t.2.2 (Lag.records (i.val+1) (unified T B))

def fee (q : ℕ) (a : Item) (t : SectionKey) (l : ℕ) :=
  if a.1.1+t.2.1+a.2.2.1+l ≤ q then rateAt q a (l,t) else 0

theorem feeNN (q : ℕ) (a : Item) (t : SectionKey) (l : ℕ) : 0 ≤ fee q a t l := by
  unfold fee
  split
  · exact div_nonneg (Nat.cast_nonneg _) (denominatorAtPos _).le
  exact le_rfl

def part (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (t : SectionKey) (l : ℕ) :=
  scale B a * ((source T B d a t l:ℚ) * fee (i.val+1) a t l)

theorem partNN (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (t : SectionKey) (l : ℕ) :
    0 ≤ part T B d a t l :=
  mul_nonneg (scaleNN B a) (mul_nonneg (Nat.cast_nonneg _) (feeNN ..))

theorem partBound (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (k : LagKey)
    (hm : a.1.2.2.1 ∈ Bands.first d) (hk : k ∈ neededLag (i.val+1) a) :
    lagCost T d a k ≤ part T B d a k.2 k.1 := by
  have hh := (mem_filter.mp hk).2.1
  unfold lagCost
  rw [numeratorEq _ _ _ _ hh]
  apply le_trans (mul_le_mul_of_nonneg_left (condensedBound T B _ _ _ _ _ _ hm hh)
    (div_nonneg (Nat.cast_nonneg _) (denominatorAtPos _).le))
  unfold part fee
  rw [if_pos hh.2.1]
  unfold rateAt scale source condensed
  exact le_of_eq (by ring)

theorem partSum (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (t : SectionKey)
    (hm : a.1.2.2.1 ∈ Bands.first d) :
    ∑ k ∈ sectionAt (i.val+1) a t,lagCost T d a k ≤
      ∑ l ∈ range (domain (i.val+1) a t+1),part T B d a t l := by
  have h₁ := sum_le_sum (s:=sectionAt (i.val+1) a t) (fun k hk =>
    partBound T B d a k hm (mem_filter.mp hk).1)
  apply h₁.trans
  apply le_trans (sum_le_sum_of_subset_of_nonneg (sectionEmbed _ _ _) (fun k _ _ =>
    partNN T B d a k.2 k.1))
  rw [sum_image (by intro l _ j _ h;exact congrArg Prod.fst h)]

def projected (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (t : SectionKey) (y : ℕ) :=
  ∑ l ∈ range (domain (i.val+1) a t+1),source T B d a t l * y^l

def quotedPair (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (t : SectionKey) (z m : ℚ) :=
  scale B a * ((projected T B d a t 1:ℚ)*(z-m)+(projected T B d a t 2:ℚ)*m)

theorem pairBound (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item) (t : SectionKey)
    (hm : a.1.2.2.1 ∈ Bands.first d) (z m : ℚ)
    (envelope : ∀ l ∈ range (domain (i.val+1) a t+1),fee (i.val+1) a t l ≤ z+((2:ℚ)^l-1)*m) :
    ∑ k ∈ sectionAt (i.val+1) a t,lagCost T d a k ≤ quotedPair T B d a t z m := by
  apply (partSum T B d a t hm).trans
  unfold part quotedPair projected
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (twoMoments _ _ (fun l => fee (i.val+1) a t l) z m envelope)
    (scaleNN B a)

#print axioms pairBound

def sections (q : ℕ) (a : Item) := (neededLag q a).image Prod.snd

theorem bySections (T : Frames i) (d : Fin 4) (a : Item) :
    massAt T d a = ∑ t ∈ sections (i.val+1) a,
      ∑ k ∈ sectionAt (i.val+1) a t, lagCost T d a k := by
  have inside : ∀ k ∈ neededLag (i.val+1) a, k.2 ∈ sections (i.val+1) a :=
    fun k hk => mem_image_of_mem _ hk
  rw [sparseMass,←sum_fiberwise_of_maps_to inside] <;> rfl

def blendPrice (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item)
    (C : ℕ) (z m f : SectionKey → ℚ) (t : SectionKey) :=
  if a.1.1+t.2.1 ≤ C then quotedPair T B d a t (z t) (m t) else f t

theorem blendBound (T : Frames i) (B : WidthBasis i) (d : Fin 4) (a : Item)
    (C : ℕ) (z m f : SectionKey → ℚ)
    (hm : a.1.2.2.1 ∈ Bands.first d)
    (envelope : ∀ t ∈ sections (i.val+1) a, a.1.1+t.2.1 ≤ C →
      ∀ l ∈ range (domain (i.val+1) a t+1),fee (i.val+1) a t l ≤ z t+((2:ℚ)^l-1)*m t)
    (rest : ∀ t ∈ sections (i.val+1) a, C < a.1.1+t.2.1 →
      ∑ k ∈ sectionAt (i.val+1) a t,lagCost T d a k ≤ f t) :
    massAt T d a ≤ ∑ t ∈ sections (i.val+1) a,blendPrice T B d a C z m f t := by
  rw [bySections]
  apply sum_le_sum
  intro t ht
  unfold blendPrice
  split
  next h => exact pairBound T B d a t hm _ _ (envelope t ht h)
  next h => exact rest t ht (Nat.lt_of_not_ge h)

#print axioms blendBound
