import Uniform2754OrdinaryHistoryProbeSignedCharge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

def sites (w : Path) (d : Fin 10) : Finset Site :=
  univ.filter fun y => frontier w d.val y
def edge (s : Site) (l : ℕ) : Finset Site :=
  univ.filter fun y => ∃ j : ℕ,j<l ∧ Geometry.same y.val (2*(s.val:ℤ)+1024+j)
def actors (w : Path) (d : Fin 10) : Finset Site :=
  if d.val<4 then sites w d else if d.val=9 then edge (w.site 44) 3
    else univ.filter fun y => AliasSite y (w.site (36+d.val))

def line (z : ℤ) (l : ℕ) :=
  (range l).image (fun j : ℕ => (⟨((z+j)%2049).toNat,by omega⟩ : Site))

theorem lineMem {y : Site} {z : ℤ} {l : ℕ} (j : ℕ) (hj : j<l)
    (e : Geometry.same y.val (z+j)) : y ∈ line z l := by
  apply mem_image.mpr
  refine ⟨j,mem_range.mpr hj,Fin.ext ?_⟩
  unfold Geometry.same at e
  have := y.isLt
  change ((z+j)%2049).toNat=y.val
  omega

theorem sitesCard (w : Path) (d : Fin 10) : (sites w d).card ≤ 2^d.val+1 := by
  let z := size d.val*(w.site 36).val+1024
  suffices s : sites w d ⊆ line z (2^d.val+1) from
    (card_le_card s).trans (card_image_le.trans (by simp))
  intro y hy
  obtain ⟨b,⟨j,l,u,t⟩,r⟩ := (mem_filter.mp hy).2
  have c : size d.val = ((2^d.val:ℕ):ℤ) := by simp [Geometry.size]
  rcases r with r|r
  · apply lineMem j.toNat (by omega)
    unfold z
    unfold Geometry.same at *
    omega
  apply lineMem (j.toNat+1) (by omega)
  unfold z
  unfold Geometry.same at *
  omega

def count (d : Fin 10) : ℕ := if d.val<4 then 2^d.val+1 else if d.val=9 then 3 else 2
theorem actorsCard (w : Path) (d : Fin 10) : (actors w d).card ≤ count d := by
  unfold actors count
  split
  · exact sitesCard w d
  split
  · have s : edge (w.site 44) 3 ⊆ line (2*(w.site 44).val+1024) 3 := by
      intro y hy
      obtain ⟨j,h,e⟩ := (mem_filter.mp hy).2
      exact lineMem j h e
    exact (card_le_card s).trans (card_image_le.trans (by simp))
  let z : ℤ := (w.site (36+d.val)).val+1024
  have s : (univ.filter fun y => AliasSite y (w.site (36+d.val))) ⊆ line z 2 := by
    intro y hy
    rcases (mem_filter.mp hy).2 with h|h
    · exact lineMem 0 (by decide) (by simpa [z] using h)
    exact lineMem 1 (by decide) (by unfold z;unfold Geometry.same at *;omega)
  exact (card_le_card s).trans (card_image_le.trans (by simp))

def common (w : Path) := univ.biUnion fun d : Fin 10 => (actors w d).image (fun y => (d,y))
theorem commonBound (w : Path) : (common w).card ≤ 32 := by
  have h : (∑ d : Fin 10,count d) = 32 := by decide +kernel
  rw [←h]
  refine card_biUnion_le.trans (sum_le_sum (fun d _ => card_image_le.trans (actorsCard w d)))
#print axioms commonBound
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
