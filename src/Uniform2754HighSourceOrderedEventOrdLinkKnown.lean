import Uniform2754HighSourceOrderedEventOrdLinkLocal

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b : Fin 11) {n : ℕ}

/-- Values determined by the target path, its earlier digits and all
helpers' earlier resolution and site membership records. -/
def knownAt {α : Type} (F : Population n → α) : Prop :=
  ∀ z w, jointCell k b z w → F w = F z

theorem entry_known : knownAt k b (atCount k (4*b.val) (n := n)) := by
  intro z w h
  have he : ∀ i, onS k w.1 (w.2 i) (4*b.val) ↔ onS k z.1 (z.2 i) (4*b.val) := by
    intro i
    have hp : onS k w.1 (w.2 i) (4*b.val) ↔ onS k z.1 (w.2 i) (4*b.val) := by
      simp only [onS,h.1.1]
    exact hp.trans ((h.2 i).2.2 _ le_rfl)
  simp only [atCount,he]

theorem count_le (t : ℕ) (z : Population n) : atCount k t z ≤ n := by
  unfold atCount
  exact List.count_le_length.trans (by rw [List.length_ofFn])

theorem cell_congr (z : Population n) (F G : Population n → ℚ)
    (h : ∀ w, jointCell k b z w → F w = G w) :
    weight (jointCell k b z) F = weight (jointCell k b z) G := by
  unfold weight
  apply congrArg avg
  funext w
  by_cases hw : jointCell k b z w
  · simp [hw,h w hw]
  simp [hw]

#print axioms entry_known
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
