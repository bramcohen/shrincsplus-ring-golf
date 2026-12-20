import Uniform2754HighSourceOrderedEventOrdNegativeStart
import Uniform2754HighSourceOrderedEventOrdNegativeRelease

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (H : Ticket → Prop)

theorem alias_miss {y : Ticket} {d : ℕ} (ho : ¬onS k x y d)
    (hm : (Event.path k y).site d ∉ aliases k x d) :
    ¬resolves k x y d ∧ ¬onS k x y (d+1) :=
  ⟨fun hr => hm (mem_union_left _ (mem_erase.mpr ⟨ho,resolves_site_mem k x y d hr⟩)),
   fun ha => hm (mem_union_right _ (mem_erase.mpr ⟨ho,arrive_site_mem k x y d ha⟩))⟩

theorem pending_misses {y : Ticket} {t : ℕ} (h : pending k x H t y)
    {d : ℕ} (hd : d < t) : ¬resolves k x y d ∧ ¬onS k x y (d+1) := by
  have ho : ¬onS k x y d := by
    apply pending_off k x H
    refine ⟨h.1,h.2.1,?_⟩
    intro i hi
    obtain ⟨hi,hw⟩ := mem_filter.mp hi
    exact h.2.2 i (mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans hd),hw⟩)
  by_cases hw : Event.width k * 2^d ≤ 1024
  · exact ⟨wide_zero_res k x d hw y ho,wide_zero_arr k x d hw y ho⟩
  exact alias_miss k x ho (h.2.2 d (mem_filter.mpr ⟨mem_range.mpr hd,lt_of_not_ge hw⟩))

theorem released_misses {s t : ℕ} (ho : ∀ y, H y → ¬onS k x y (s+10))
    {y : Ticket} (h : released k x H s t y) {d : ℕ} (hl : s+10 ≤ d) (hd : d < t) :
    ¬resolves k x y d ∧ ¬onS k x y (d+1) := by
  rcases hl.eq_or_lt with e|he
  · subst d
    exact alias_miss k x (ho y h.1) h.2.1
  apply alias_miss k x _ (h.2.2 d (mem_Ico.mpr ⟨he,hd⟩))
  apply released_off k x H s ho he
  refine ⟨h.1,h.2.1,?_⟩
  intro i hi
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  exact h.2.2 i (mem_Ico.mpr ⟨h1,h2.trans hd⟩)

#print axioms released_misses
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
