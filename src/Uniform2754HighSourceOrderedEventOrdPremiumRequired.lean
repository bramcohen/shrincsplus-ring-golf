import Uniform2754HighSourceOrderedEventOrdPremiumFront

/-! On a missing day, the absence of a visit already follows from the
absence of a Direct resolution. The recursion can therefore test Joined. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {q : ℕ} (k : Fin 3) (x : Ticket) (a : ℕ) (R : Finset (Fin 4))

def neededRoots (S : Finset ↥R) :=
  maskRoots (Event.path k x) (blockDay a R) S

theorem missing_required (ha : a + 4 ≤ 46) (S : Finset ↥R) (b : Bucket q)
    (he : missing k x a R b = S) :
    S ⊆ blockMask k x a R b ↔ required k (neededRoots k x a R S) a ∅ b := by
  constructor
  · intro hs
    refine ⟨by simp,?_⟩
    intro t _ _ z hz
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
    obtain ⟨h,ht⟩ := mem_filter.mp hd
    rw [← ht]
    exact (mem_filter.mp (hs h)).2.1
  · intro h d hd
    have hm := he.symm ▸ hd
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,?_⟩
    · apply h.2 (blockDay a R d + 1) (by unfold blockDay; omega)
        (by unfold blockDay; have := d.val.isLt; omega)
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨hd,rfl⟩,rfl⟩
    · rintro ⟨i,hi⟩
      exact (mem_filter.mp hm).2 ⟨i,Or.inl hi⟩

#print axioms missing_required
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
