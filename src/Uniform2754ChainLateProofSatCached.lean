import Uniform2754ChainLateProofSatCachedRaw
import Uniform2754ChainLateProofSatChannelRead
import Uniform2754ChainPrefixProofPacketPrice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Reentry.Paired Reentry.Paired.Forest
open Reentry.Paired.Forest.Single Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse Mixed Mixed.Packed Mixed.Ending Mixed.Kernel
open _root_.Uniform2754.LateProduct
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

theorem cachedChannels_valid (checked : Fast.FixedMatrices) {u b k d : ℕ} {i : Bool}
    (hu : Width u) (hb : b < 10) (hk : k+d ≤ 28) (hl : 8 ≤ b → k+d ≤ 10)
    (first : b = 0 → i = false ∧ d = 0) :
    (cachedChannels u b).Valid (sourceDeck 28 u b) k d i := by
  intro e he o t s ht hs
  exact Fast.channel_read (u := u) (b := b) (i := i) (o := o) (k := k)
    (e := e) (l := d-e) checked (sourceOK 28 u b) hu (by omega) ht (by omega)
    (by intro h; have := hl h; omega)
    (by intro h; obtain ⟨a, hd⟩ := first h; exact ⟨a, by omega⟩)
    Fast.Tail.lines Fast.Tail.valid

#print axioms cachedChannels_valid
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
