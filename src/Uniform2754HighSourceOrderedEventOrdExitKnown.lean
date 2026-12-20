import Uniform2754HighSourceOrderedEventOrdExitKey

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


variable (k : Fin 3) (d : ℕ) {n : ℕ} {z w : Population n}

theorem exit_clipped (h : exitCell k d z w) :
    clipped k (4*d) w = clipped k (4*d) z := by
  have he : ∀ i, onS k w.1 (w.2 i) (4*d) ↔ onS k z.1 (z.2 i) (4*d) := by
    intro i
    apply Iff.trans _ ((h.2.2 i).2.2 _ le_rfl)
    simp only [onS,h.1]
  simp only [clipped,atCount,he]

theorem exit_observed (h : exitCell k d z w) (b : Fin 11) (hb : b.val < d) :
    observedBlock k b w = observedBlock k b z := by
  unfold observedBlock outcomes
  apply congrArg List.ofFn
  funext i
  have hs := h.2.2 i
  have he : board k w.1 (4*b.val) 4 (w.2 i) = board k z.1 (4*b.val) 4 (z.2 i) := by
    funext j
    have hr : resolves k w.1 (w.2 i) (4*b.val+j.val) ↔
        resolves k z.1 (z.2 i) (4*b.val+j.val) := by
      apply Iff.trans _ (hs.2.1 _ (by omega))
      simp only [resolves,h.1,h.2.1 (4*b.val+j.val) (by omega)]
    simp only [board,hist,hr]
  have ho : onS k w.1 (w.2 i) (4*b.val+4) ↔ onS k z.1 (z.2 i) (4*b.val+4) := by
    apply Iff.trans _ (hs.2.2 _ (by omega))
    simp only [onS,h.1]
  simp only [observed,he,ho]

theorem exit_accumulated (h : exitCell k d z w) (R : Fin 11 → Rule) (s : ℕ) :
    accumulated k R s d w = accumulated k R s d z := by
  apply prod_congr rfl
  intro b hb
  rw [charge,charge,exit_observed k d h b (mem_filter.mp hb).2.2]

#print axioms exit_accumulated
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
