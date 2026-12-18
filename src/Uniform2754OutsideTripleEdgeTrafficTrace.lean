import Uniform2754OutsideTripleEdgeTraceBase
import Uniform2754OutsideTripleOverlapTight
import Uniform2754OutsideTripleOwnerWeight
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths Repair Interior
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {n j : ℕ} {T : List ℕ} {D : Traffic n}

theorem fitTight (h : D.Tight j T) (hj : j≤27) (w : Path) (i : Fin n) (U : Finset ℕ) :
    valid (listed w (D.times i) (D.starts i) (D.centers i) U) ∧
      time (listed w (D.times i) (D.starts i) (D.centers i) U) ≤ j := by
  apply fitList _ _ (by omega)
  intro p hp
  have cen (t) (m : t∈D.centers i) : t < j := by
    obtain ⟨v,u,e,_⟩ := h.needed i t m
    exact e.trans_lt (h.limitSlot _ _ u)
  rw [raw,List.mem_append,List.mem_append] at hp
  rcases hp with (a|b)|c
  · obtain ⟨t,m,e⟩ := List.mem_flatMap.mp a
    have lo := h.limitSlot i t (mem_toList.mp m)
    simp only [directSites,pair,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl <;> simp <;> omega
  · obtain ⟨t,m,e⟩ := List.mem_flatMap.mp b
    have lo := cen _ (h.startsNeeded _ _ (mem_toList.mp m))
    simp only [startSites,pair,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl <;> simp <;> omega
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp c
  exact (cen _ (mem_toList.mp m)).le

#print axioms fitTight
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
