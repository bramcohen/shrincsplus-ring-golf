import Uniform2754HighSourceOrderedEventOrdSourceSound
import Uniform2754HighSourceOrderedEventOrdSourceTiles
import Uniform2754HighSourceOrderedEventOrdSourceCeiling

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem tile_bound {d k t : ℕ} (hd : d+t ≤ 18) (hk : k+t ≤ 11)
    {start words n w charges prices count : ℕ}
    (hw : Code.mismatch d k t start words n = 0)
    (hp : Code.failures w charges prices count = 0)
    {i j : ℕ} (hi : i < n) (hj : j < count)
    (hlink : Code.field words 304 i = w) :
    CoversAt d k t (Code.field charges 96 j) (2^96) (2^48) (start+i)
      (Code.field prices 49 j) := by
  apply sound hd hk
  rw [tile_word hw hi,hlink]
  exact tile_valid hp hj

def chargeTest (q c : ℕ) : Prop :=
  (q * 2^87) * 2^96 + c^2 ≤ c * 2^96

theorem certified {d k t : ℕ} (hd : d+t ≤ 18) (hk : k+t ≤ 11)
    {q c : ℕ} (he : chargeTest q c)
    (f : ℕ → ℕ) (hc : ∀ s < 2049, CoversAt d k t c (2^96) (2^48) s (f s))
    (h b i j : ℕ) (hj : j < 2^b) :
    min 1 (estimate d k ((i+j)%2049) t (charge (4*(q:ℚ)/2048) h)) ≤
      (maximum f b i : ℚ)/2^48 := by
  have ha := schedule_bound hd hk (by decide : 0 < (2:ℕ)^96)
    (by decide : 0 < (2:ℕ)^48) (a := q*2^87) he f hc h b i j hj
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ha
  rw [show (q:ℚ)*2^87/2^96 = 4*q/2048 by ring] at ha
  exact ha

#print axioms tile_bound
#print axioms certified
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
