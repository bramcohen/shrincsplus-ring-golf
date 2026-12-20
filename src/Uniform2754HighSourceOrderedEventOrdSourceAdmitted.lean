import Uniform2754HighSourceOrderedEventOrdSourceJoinLog
import Uniform2754HighSourceOrderedEventOrdSourceGateRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Marker

def admits (k : Fin 3) (r : Ticket) (H : Ticket → Prop) (t : ℕ) (p : Rate) :=
  ∀ z, H z → ¬onS k r z t → ∀ b,
    probability (fun s => sameLog k r H z t s ∧ offEvent k r t b s) ≤
      probability (sameLog k r H z t) * component p b

theorem admitted {k : Fin 3} {r : Ticket} {H K : Ticket → Prop} {t : ℕ} {p : Rate}
    (ha : admits k r H t p) (hk : logEvent k r H K t) (ho : ∀ s, K s → ¬onS k r s t) :
    probability (fun s => K s ∧ resolves k r s t) ≤ probability K * p.resolve ∧
    probability (joining k r K t) ≤ probability K * p.arrive := by
  have hu : ∀ b, probability (fun s => K s ∧ offEvent k r t b s) ≤
      probability K * component p b := by
    intro b
    rw [←weight_test,←weight_const]
    apply log_sum k r K (t := t)
    intro z hz
    rw [sublog_eq k r H K hk hz,weight_test,weight_const]
    exact ha z (hk.1 z hz) (ho z hz) b
  constructor
  · apply le_trans _ (hu false)
    exact probMono fun s h => ⟨h.1,ho s h.1,h.2⟩
  apply le_trans _ (hu true)
  exact probMono fun s h => ⟨h.1.1,ho s h.1.1,h.2⟩

#print axioms admitted
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
