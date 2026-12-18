import Uniform2754OrdinaryHistoryProbeSignedSource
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

def entire (w : Path) := univ.filter fun z : Point => frontier w z.1.val z.2

theorem entireFront (w : Path) : ∀ s ∈ entire w,frontier w s.1.val s.2 :=
  fun _ hs => (mem_filter.mp hs).2

theorem entireBound (w : Path) : (entire w).card ≤ 1033 := by
  have h : (∑ d : Fin 10,(2^d.val+1)) = (1033:ℕ) := by decide +kernel
  let f := fun d : Fin 10 => (sites w d).image fun y => (d,y)
  have s : entire w ⊆ univ.biUnion f := by
    rintro ⟨d,y⟩ hy
    exact mem_biUnion.mpr ⟨d,mem_univ _,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hy).2⟩)⟩
  rw [←h]
  exact (card_le_card s).trans (card_biUnion_le.trans
    (sum_le_sum fun d _ => card_image_le.trans (sitesCard w d)))

variable {a w : Path} {c : PhysicalRanks.Column} {q : Probe}
theorem Seen.same {u v : Point} (e : Seen w a u) (f : Seen w a v) : u=v := by
  rcases u with ⟨i,x⟩
  rcases v with ⟨j,y⟩
  change frontier w i.val x ∧ a.site (36+i.val)=x at e
  change frontier w j.val y ∧ a.site (36+j.val)=y at f
  obtain ⟨e,rfl⟩ := e
  obtain ⟨f,rfl⟩ := f
  have h : i=j := Fin.ext (unique e f (by omega) (by omega))
  subst j;rfl

theorem reportSeen (start : (completePath a c).site 36 ≠ w.site 36)
    (ok : Possible w (completePath a c) q) :
    ∃ r : Atom (entire w),report (entire w) a c = some r ∧
      (r.1.val ∈ common w ∨ r.1.val ∈ extra w q) := by
  obtain ⟨z,h,e⟩ : ∃ z, (z ∈ common w ∨ z ∈ extra w q) ∧ Seen w (completePath a c) z := by
    rcases triggered start ok with ⟨z,h,g⟩|⟨z,h,g⟩
    · exact ⟨z,Or.inl h,g⟩
    exact ⟨z,Or.inr h,g⟩
  have sel : ∃ r : entire w,selectedSite a c r.val := by
    refine ⟨⟨z,mem_filter.mpr ⟨mem_univ _,e.1⟩⟩,?_⟩
    exact (extSite a c (t:=36+z.1.val) (by omega)).symm.trans e.2
  have f : Seen w (completePath a c) sel.choose.val :=
    ⟨entireFront w _ sel.choose.property,(extSite a c (by omega)).trans sel.choose_spec⟩
  rw [report,dif_pos sel]
  refine ⟨_,rfl,?_⟩
  simpa only [f.same e] using h
#print axioms entireBound
#print axioms reportSeen
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
