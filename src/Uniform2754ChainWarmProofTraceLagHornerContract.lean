import Uniform2754ChainWarmProofTraceLagHornerInvoiceNat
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
def compactList (q k : ℕ) : Finset Send.Shared.Index :=
  (range (k+1) ×ˢ range (q-k+1) ×ˢ range (q+1)).filter fun x => x.2.2 ≤ x.2.1+x.1

def choices (q : ℕ) (d : Fin 4) (k : ℕ) :=
  (Bands.first d) ×ˢ (univ : Finset Mask) ×ˢ compactList q k

def rectangles (q : ℕ) (d : Fin 4) (k lim : ℕ) : Finset Item :=
  (choices q d k).image fun x => ((k,lim,x.1,x.2.1),x.2.2)

def retained (q : ℕ) (d : Fin 4) :=
  (activeKeys q).filter fun a => a.1.2.2.1 ∈ Bands.first d

private theorem within {q : ℕ} {d : Fin 4} :
    retained q d ⊆ (range (q+1)).biUnion fun k =>
      (range (q+1)).biUnion fun l => rectangles q d k l := by
  rintro ⟨⟨k,l,m,v⟩,s,p,y⟩ ha
  obtain ⟨hb,hm⟩ := mem_filter.mp ha
  obtain ⟨hc,hed⟩ := mem_filter.mp hb
  have hk : k < q+1 := mem_range.mp (mem_product.mp (mem_product.mp hc).1).1
  obtain ⟨hu,hv⟩ := mem_filter.mp hed
  have hy : y < q+1 := mem_range.mp (mem_product.mp (mem_product.mp hu).2).2
  change (l ≤ q ∧ s ≤ k ∧ p+k ≤ q) ∧ y ≤ p+s at hv
  refine mem_biUnion.mpr ⟨k, mem_range.mpr (by omega), mem_biUnion.mpr
    ⟨l,mem_range.mpr (by omega),mem_image.mpr ⟨(m,v,s,p,y),?_,rfl⟩⟩⟩
  simp only [choices,compactList,mem_product,mem_range,mem_univ,mem_filter,true_and]
  exact ⟨hm,⟨by omega,by omega,by omega⟩,by omega⟩

private theorem flatten (q : ℕ) (d : Fin 4) (f : Item → ℕ) :
    ∑ a ∈ retained q d, f a ≤
      ∑ k ∈ range (q+1), ∑ x ∈ choices q d k, ∑ l ∈ range (q+1),
        f ((k,l,x.1,x.2.1),x.2.2) := by
  apply le_trans (sum_le_sum_of_subset within)
  rw [sum_biUnion]
  · apply sum_le_sum
    intro k _
    rw [sum_biUnion,sum_comm (s:=choices q d k)]
    · apply sum_le_sum
      intro l _
      rw [rectangles,sum_image]
      rintro ⟨m,v,x⟩ _ ⟨m',v',x'⟩ _ h
      simpa [and_assoc] using h
    intro l _ r _ diff
    apply disjoint_left.mpr
    intro a h k'
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    obtain ⟨y,_,h⟩ := mem_image.mp k'
    exact diff (congrArg (fun z : Item => z.1.2.1) h.symm)
  intro k _ r _ diff
  apply disjoint_left.mpr
  intro a h k'
  obtain ⟨l,_,h⟩ := mem_biUnion.mp h
  obtain ⟨z,_,k'⟩ := mem_biUnion.mp k'
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  obtain ⟨y,_,h⟩ := mem_image.mp k'
  exact diff (congrArg (fun z : Item => z.1.1) h.symm)

def panelFee (q : ℕ) (d : Fin 4) (a : Item) :=
  menuNat q d a * a.2.2.1.factorial * 2048^(q-(a.2.1+a.2.2.1))

def activeBill (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (k : ℕ) (x : Mask × Mask × Send.Shared.Index) (j b : ℕ) :=
  let a : Item := ((k,Send.Sleep.capAt (i.val+1) (j+b),x.1,x.2.1),x.2.2)
  panelFee (i.val+1) d a * combinedPart T B cap Z₁ Z₂ a j b

def contracted (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) :=
  ∑ k ∈ range (i.val+1+1), ∑ x ∈ choices (i.val+1) d k,
    ∑ j ∈ range (k-x.2.2.1+1), ∑ b ∈ range (min 26 (i.val+1-k+1)),
      activeBill T B d cap Z₁ Z₂ k x j b

theorem contractBound (T : Frames i) (B : WidthBasis i) (d : Fin 4) (cap : ℕ)
    (Z₁ Z₂ : Lag.Horner.Schedule) (h : 5 ≤ i.val+1) :
    subtotalNat T B d cap Z₁ Z₂ ≤ contracted T B d cap Z₁ Z₂ := by
  simp only [subtotalNat,entryTotal,←sum_filter]
  apply le_trans (b:=∑ a ∈ retained (i.val+1) d, panelFee (i.val+1) d a * totalFast T B cap Z₁ Z₂ a)
  · exact sum_le_sum fun a _ => Nat.mul_le_mul_left _ (totalFastBound ..)
  apply le_trans (flatten ..)
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro x _
  simp only [totalFast,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [sum_eq_single_of_mem (Send.Sleep.capAt (i.val+1) (j+b))
    (mem_range.mpr (by unfold Send.Sleep.capAt; split <;> omega))]
  · exact le_rfl
  intro l _ neq
  simp [combinedPart,Ne.symm neq]

#print axioms contractBound
