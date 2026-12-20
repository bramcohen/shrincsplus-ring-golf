import Uniform2754HighSourceOrderedEventOrdSourceRows
import Uniform2754HighSourceOrderedEventOrdSourceCertified

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

variable {d k t charges : ℕ} (rows : Code.Rows d k t charges 0 2049)

def lookup (j s : ℕ) := Code.field (rows.get s) 49 j

theorem covers_lookup (hd : d+t ≤ 18) (hk : k+t ≤ 11) {j : ℕ} (hj : j < 26)
    (s : ℕ) (hs : s < 2049) :
    CoversAt d k t (Code.field charges 96 j) (2^96) (2^48) s (lookup rows j s) := by
  have h := rows.ok s hs
  rw [zero_add] at h
  exact sound hd hk (tile_valid h hj)

theorem lookup_bound (hd : d+t ≤ 18) (hk : k+t ≤ 11) {q j : ℕ} (hj : j < 26)
    (he : chargeTest q (Code.field charges 96 j)) (h b i r : ℕ) (hr : r < 2^b) :
    min 1 (estimate d k ((i+r)%2049) t (charge (4*(q:ℚ)/2048) h)) ≤
      (maximum (lookup rows j) b i : ℚ)/2^48 :=
  certified hd hk he _ (covers_lookup rows hd hk hj) h b i r hr

#print axioms lookup_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
