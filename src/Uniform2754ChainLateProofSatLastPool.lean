import Uniform2754ChainLateProofSatPoolCost
import Uniform2754ChainPrefixProofRep
import Uniform2754ChainFootprintUniversalLate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Reentry.Paired Reentry.Paired.Forest
open Reentry.Paired.Forest.Single Reentry.Paired.Forest.Single.Prefix
open Mixed.Coarse Mixed Mixed.Packed Mixed.Ending Mixed.Kernel
noncomputable section
set_option maxHeartbeats 2000000

def lastPool : Sat.PoolRates :=
  Sparse.Port.value (sourceDeck 28 16 8) Gather.Universal.Late.pool 28

theorem lastPool_valid (u : ℕ) {b n : ℕ} (lo : 8 ≤ b) (hi : b < 11) :
    lastPool.Valid (sourceDeck 28 u b) n := by
  rw [groupedDeck 28 u b hi]
  have hu : repWidth u b = 16 := if_neg (by omega)
  have hb : repBlock b = 8 := by unfold repBlock; split_ifs <;> omega
  rw [hu,hb]
  intro k d _ i o s hs
  exact (Sparse.Port.value_eq
    (Gather.Universal.Late.pool_valid (sourceOK 28 16 8) le_rfl) k d i o s hs).symm

#print axioms lastPool_valid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
