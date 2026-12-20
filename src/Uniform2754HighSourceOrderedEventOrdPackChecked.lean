import Uniform2754HighSourceOrderedEventOrdPackMatrix

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed
open Marker
variable (B U : Marker.Block) (k : Fin 3) (b : Fin 11) (p : Phase) (fee : Fin 4 → ℚ)
  {q m : ℕ} (H : Marker.Matrix) (A : ℕ → Res → Input)

theorem checked (hq : 29 ≤ q) (hm : m ≤ 8) (hb : B.Match U) (hs : B.rates.length ≤ 8)
    (he : ∀ c ≤ 16, ∀ S j, j < 17 → entries k b p fee q m c S j ≤ H c S j)
    (hf : ∀ i, 0 ≤ fee i ∧ fee i ≤ 1)
    {u v w : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ v i) (hv : ∀ i < 16, v i ≤ v (i+1))
    (hvw : ∀ i ≤ 16, v i ≤ w i)
    (ha : ∀ c ≤ 16, Exact U p H w (A c) c)
    (hp : ∀ c ≤ 16, (∑ S, (A c S).price U.rates.length 16) ≤ u c) :
    (B.row p fee).Checked k b q m u v := by
  apply B.checked_upper U k b p fee q m H hb hs _ hf hn hv hvw
  · intro c hc
    rw [←price_total _ _ _ _ _ _ (ha c hc)]
    exact hp c hc
  intro c hc S j hj
  rw [←entries_eq _ _ _ _ hq hm]
  exact he c hc S j hj

#print axioms checked
end Packed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
