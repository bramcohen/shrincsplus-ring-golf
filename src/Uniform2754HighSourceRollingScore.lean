import Uniform2754HighSourceRollingProject
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
noncomputable section
set_option maxHeartbeats 1600000

theorem packedMono (L : List Step) {T U : Table} (H k : ℕ)
    (le : ∀ p,p.load≤H → T p≤U p) (h d i j : ℕ) :
    Joint.packed (project (run L T) H k) h d i j ≤
      Joint.packed (project (run L U) H k) h d i j := by
  rw [projection,projection]
  apply sum_le_sum
  intro z hz
  have m := (mem_filter.mp hz).2
  refine mul_le_mul_of_nonneg_right (runMono L _ (fun p hp => le p ?_)) (by positivity)
  simp only [Census.load] at hp ⊢
  omega

theorem scoreCeiling (u : Joint.Query) (hu : u.grant.ok) (p : ℕ → ℚ) (pp : ∀ i,0≤p i)
    (L : List Step) (x : Ledger) (H k : ℕ) (F : ℕ → ℕ → ℚ)
    (le : ∀ c h,c+h≤H → perRole (lookup x c) h ≤ F c h) :
    Return.score u p (Joint.packed (project (run L (prices x)) H k)) ≤
    Return.score u p (Joint.packed (project (run L (seed F)) H k)) := by
  apply Return.scoreMono u hu pp (projectValid L x H k) (fun _ => le_rfl)
  intro h d i j _
  apply packedMono
  intro z m
  unfold prices seed
  split
  · exact le _ _ (by unfold Census.load at m;omega)
  exact le_rfl
#print axioms scoreCeiling
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
