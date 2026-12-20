import Uniform2754HighSourceOrderedEventOrdPackTable
import Uniform2754HighSourceOrderedEventOrdPackWindow

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw
open Marker

theorem Available.checked {k : Fin 3} {b : Fin 11} {p : Phase} {q m scale R : ℕ} {words : Words}
    (h : Available k b p q m scale R words) (hq : 29 ≤ q) (hm : m ≤ 8) (ht : 0 < scale)
    (B U : Marker.Block) (fee : Fin 4 → ℚ) (A : ℕ → Res → Input)
    (hb : B.Match U) (hs : B.rates.length ≤ 8)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    {u v w : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ v i) (hv : ∀ i < 16, v i ≤ v (i+1))
    (hvw : ∀ i ≤ 16, v i ≤ w i)
    (ha : ∀ c ≤ 16, Exact U p (rounded p fee q m scale R words) w (A c) c)
    (hp : ∀ c ≤ 16, (∑ S, (A c S).price U.rates.length 16) ≤ u c) :
    (B.row p fee).Checked k b q m u v := by
  apply B.checked_upper U k b p fee q m (rounded p fee q m scale R words)
    hb hs _ hf hn hv hvw
  · intro c hc
    rw [←price_total _ _ _ _ _ _ (ha c hc)]
    exact hp c hc
  intro c hc S j hj
  exact h.bound hq hm ht fee c hc S j (by omega)

#print axioms Available.checked
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
