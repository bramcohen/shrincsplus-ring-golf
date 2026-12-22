import Uniform2754ChainLateProofSatAtlas

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Jobs
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 1200000

theorem Sweep.clipped {J : Jobs} {S : Store} {I V : Page}
    {u b n lo hi : ℕ} (h : J.Sweep S u b n I (fun _ _ _ => 0) lo hi)
    (hn : n ≤ 10) (hb : b ≠ 0) (R : PoolRates) :
    J.Sweep S u b n I (clippedTail R V u b n) lo hi := by
  intro g hg hl
  have old := h g hg hl
  refine ⟨old.1,?_⟩
  intro j hj
  dsimp only
  have hk := (old.1.2 j hj).2.2.1
  rw [clippedTail,if_pos]
  · exact old.2 j hj
  rw [cut,if_neg hb]
  omega

#print axioms Sweep.clipped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Jobs
