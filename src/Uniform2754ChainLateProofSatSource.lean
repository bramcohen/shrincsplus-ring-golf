import Uniform2754ChainLateProofSatNoPool
import Uniform2754ChainLateProofSatCached
import Uniform2754ChainPrefixProofRep

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Reentry.Paired Reentry.Paired.Forest
open Reentry.Paired.Forest.Single Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse Mixed Mixed.Packed Mixed.Ending Mixed.Kernel
open _root_.Uniform2754.LateProduct
noncomputable section
set_option maxHeartbeats 2200000

theorem usedChannels (checked : Fast.FixedMatrices)
    {u b n : ℕ} (hu : Width u) (hb : b < 10) (hn : n ≤ 28)
    (i : Bool) (k d : ℕ) (h : Sat.LaneUsed b n i k d) :
    (cachedChannels u b).Valid (sourceDeck 28 u b) k d i := by
  obtain ⟨le,use⟩ := h
  apply cachedChannels_valid checked hu hb (le.trans hn)
  · intro hi
    rw [if_neg (by omega : b ≠ 0)] at use
    exact use
  intro hz
  rw [if_pos hz] at use
  exact use

def poolLines (u b : ℕ) : _root_.Uniform2754.DirectKernel.Lines := Fast.cache u b

theorem poolLines_valid (checked : Fast.FixedMatrices)
    {u b n : ℕ} (hu : Width u) (lo : 0 < b) (hi : b < 8) (hn : n ≤ 28)
    {W : ℕ → Bool → Bool → ℕ}
    (ok : ∀ d ≤ n, ∀ i o, (poolLines u b).Valid d i o ∧ (poolLines u b).word d i o = W d i o) :
    (Sat.packedPool W).Valid (sourceDeck 28 u b) n := by
  apply Sat.packedPool_valid hn ok
  intro k d hd i e he o t s ht hs
  have eq := cachedChannels_valid (i := i) checked hu (by omega : b < 10)
    (hd.trans hn) (by omega) (by omega) e he o t s ht hs
  rw [cachedChannels,if_pos hi] at eq
  exact eq

#print axioms usedChannels
#print axioms poolLines_valid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
