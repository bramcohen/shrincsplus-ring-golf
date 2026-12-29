import RetainLastPrice2752
import Uniform2754ChainRadiusProofJointSparse

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Duty.LatePair.Joint
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Bands.Cohorts.ChainRim
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def projectedRank (unit s : ℕ) (v : Mask) (p y j : ℕ) :=
  if j ≤ s+p then
    LastBucket2752.price HistU16B8N1.catalogue 8 unit s (p-y) y j (maskSlot v)
  else 0

theorem direct_project (unit s : ℕ) (v : Mask) (p y j : ℕ)
    (hq : s+p ≤ 28) (hy : y ≤ p) :
    directRank unit s v p y j = projectedRank unit s v p y j := by
  unfold directRank projectedRank
  split
  · rename_i hj
    exact LastBucket2752.final_eq HistU16B8N1.checked hq
      (show s+(p-y)+y = s+p by omega) hj unit (maskSlot v)
  · rfl

def checkedRank (unit s : ℕ) (v : Mask) (p y j : ℕ) :=
  if s+p ≤ 28 ∧ y ≤ p then projectedRank unit s v p y j
  else directRank unit s v p y j

theorem checkedRank_eq : checkedRank = directRank := by
  funext unit s v p y j
  rw [checkedRank]
  split
  · rename_i h
    exact (direct_project _ _ _ _ _ _ h.1 h.2).symm
  · rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Duty.LatePair.Joint
