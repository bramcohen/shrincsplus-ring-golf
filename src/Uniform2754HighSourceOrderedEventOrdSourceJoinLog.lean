import Uniform2754HighSourceOrderedEventOrdActualCoarse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

variable (k : Fin 3) (r : Ticket) (H K : Ticket → Prop)

def continuing (t : ℕ) (s : Ticket) :=
  (K s ∧ ¬resolves k r s t) ∧ ¬onS k r s (t+1)

def joining (t : ℕ) (s : Ticket) :=
  (K s ∧ ¬resolves k r s t) ∧ onS k r s (t+1)

theorem continue_log {t : ℕ} (hk : logEvent k r H K t) :
    logEvent k r H (continuing k r K t) (t+1) := by
  refine ⟨fun y hy => hk.1 y hy.1.1,?_⟩
  intro z hz y hy
  exact ⟨⟨hk.2 z hz.1.1 y (log_prefix k r H z hy (by omega)),
    fun h => hz.1.2 ((hy.2.1 t (by omega)).mp h)⟩,
    fun h => hz.2 ((hy.2.2 (t+1) le_rfl).mp h)⟩

theorem join_exposed {t : ℕ} (hk : logEvent k r H K t) (he : Exposed k t H)
    (ht : t < 46) : Exposed k (t+1) (joining k r K t) := by
  rintro i hi n s b ⟨⟨hs,hr⟩,ho⟩
  refine ⟨⟨hk.2 s hs _ ⟨he i (by omega) n s b (hk.1 s hs),?_,?_⟩,?_⟩,?_⟩
  · exact fun d hd => resolves_replace k r s i b d (by omega) (by omega)
  · intro d hd
    unfold onS
    rw [Wide.start k s i b (by omega : d ≤ i) (by omega : d ≤ 46)]
  · exact fun h => hr ((resolves_replace k r s i b t (by omega) ht).mp h)
  unfold onS
  rw [Wide.start k s i b hi ht]
  exact ho

#print axioms continue_log
#print axioms join_exposed
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
