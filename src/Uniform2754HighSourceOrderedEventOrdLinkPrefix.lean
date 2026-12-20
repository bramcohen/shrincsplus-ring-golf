import Uniform2754HighSourceOrderedEventOrdLinkEnd
import Uniform2754HighSourceOrderedEventOrdLinkKnown

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (b c : Fin 11) {n : ℕ}

theorem past_before {x y : Ticket} (h : targetPast k c x y) (hb : b ≤ c) :
    targetPast k b x y := ⟨h.1,fun t ht => h.2 t (by omega)⟩

theorem cell_before {z w : Population n} (h : jointCell k c z w) (hb : b ≤ c) :
    jointCell k b z w :=
  ⟨past_before k b c h.1 hb,fun i => log_prefix k z.1 _ _ (h.2 i) (by omega)⟩

theorem observed_before (hb : b < c) : knownAt k c (observedBlock k b (n := n)) := by
  intro z w h
  unfold observedBlock outcomes
  apply congrArg List.ofFn
  funext i
  have hs := h.2 i
  have he : board k w.1 (4*b.val) 4 (w.2 i) = board k z.1 (4*b.val) 4 (z.2 i) := by
    funext d
    have hr : resolves k w.1 (w.2 i) (4*b.val+d.val) ↔
        resolves k z.1 (z.2 i) (4*b.val+d.val) := by
      apply Iff.trans _ (hs.2.1 _ (by omega))
      simp only [resolves,h.1.1,h.1.2 (4*b.val+d.val) (by omega)]
    simp only [board,hist,hr]
  have ho : onS k w.1 (w.2 i) (4*b.val+4) ↔ onS k z.1 (z.2 i) (4*b.val+4) := by
    apply Iff.trans _ (hs.2.2 _ (by omega))
    simp only [onS,h.1.1]
  simp only [observed,he,ho]

#print axioms observed_before
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
