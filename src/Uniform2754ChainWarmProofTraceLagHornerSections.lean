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


def broadSections (q : ℕ) (a : Item) :=
  let k := a.1.1
  ((range (k-a.2.1+1)) ×ˢ (range (min 26 (q-k+1))) ×ˢ (range 26)).filter
    fun t => t.2.2 ≤ t.2.1 ∧ Send.Sleep.capAt q (t.1+t.2.1) = a.1.2.1

theorem broadIncludes (q : ℕ) (a : Item) : sections q a ⊆ broadSections q a := by
  intro t ht
  obtain ⟨⟨l,v⟩,hv,rfl⟩ := mem_image.mp ht
  obtain ⟨⟨_,hs,ha,hb,he⟩,hj⟩ := (mem_filter.mp hv).2
  dsimp only at *
  simp only [broadSections,mem_filter,mem_product,mem_range]
  exact ⟨⟨by omega,by omega,by omega⟩,ha,he⟩

theorem widen (q cap : ℕ) (a : Item) (f g : SectionKey → ℕ) :
    (∑ t ∈ sections q a, if a.1.1+t.2.1 ≤ cap then f t else g t) ≤
      ∑ j ∈ range (a.1.1-a.2.1+1),
      ∑ b ∈ range (min 26 (q-a.1.1+1)),
      ∑ h ∈ range (b+1), if Send.Sleep.capAt q (j+b)=a.1.2.1 then
        if a.1.1+b ≤ cap then
          if a.1.1+b+a.2.2.1≤q then f (j,b,h) else 0
        else g (j,b,h)
      else 0 := by
  let z : SectionKey → ℕ := fun t => if a.1.1+t.2.1 ≤ cap then
      if a.1.1+t.2.1+a.2.2.1≤q then f t else 0
    else g t
  apply le_trans (b:=∑ t ∈ sections q a, z t)
  · apply sum_le_sum
    intro t ht
    obtain ⟨⟨l,v⟩,hv,rfl⟩ := mem_image.mp ht
    have he := (mem_filter.mp hv).2.1.2.1
    dsimp only at he
    simp only [z,if_pos (by omega : a.1.1+v.2.1+a.2.2.1 ≤ q),le_refl]
  apply le_trans (b:=∑ t ∈ broadSections q a, z t)
  · exact sum_le_sum_of_subset (broadIncludes q a)
  simp only [broadSections,sum_filter,sum_product]
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro b hb
  apply le_of_eq
  have hr : b < 26 := by have := mem_range.mp hb; omega
  have hF : (range 26).filter (fun h => h≤b) = range (b+1) := by
    ext h
    simp only [mem_filter,mem_range]
    omega
  by_cases hm : Send.Sleep.capAt q (j+b)=a.1.2.1
  · simp only [hm,and_true,if_true]
    rw [←sum_filter,hF]
  · simp [hm]
