import RetainRankMerge2752
import RetainCommonProof2752

namespace RetainPacked2752.RankDot
open RetainBatch2752
open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752.Sweep (merged_scaled)
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem mass_eq (s : Config) (hu : s.u ≤ 64) (hq : s.q ≤ 28)
    (b : ℕ) (hb : b ≤ 7) (F : Price) :
    value (priceAt F) (massAt s b) = value (priceAt F) (Products.common s b) := by
  induction b generalizing F with
  | zero => rw [massAt, Products.common]
  | succ b ih =>
    rw [massAt, Products.common]
    split
    · rfl
    rw [radix_eq, radix_eq, merge_eq, Products.inject, cachedMerged_eq,
      merged_scaled _ _ _ _ F hu (by omega) hq, merged_scaled _ _ _ _ F hu (by omega) hq]
    exact congrArg (fun x => x + Products.multiplier s.u s.q b *
      value (freshPrice s.u b s.q F) (youngList s.u b s.q (mass s (b-1))))
      (ih (by omega) (fun inc _ w => ordinaryPrice s.u b s.q F (inc,w)))

end RetainPacked2752.RankDot
