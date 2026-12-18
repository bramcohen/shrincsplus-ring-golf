import Uniform2754ChainLateProofCount
import Uniform2754WorkerClassEightWideSound

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Wide
open Cover Finset

theorem count_eq (m : ℕ) (l r : ℤ) : count m l r = countAt 0 11 11 m l r := by
  induction m generalizing l r with
  | zero => rfl
  | succ m ih =>
    rw [count, countAt]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Nat.zero_le, true_and, ih]
    rfl

theorem shapeBound (m : ℕ) (hm : m ≤ 79) :
    (templates 11 m).card ≤ shapeCount m := by
  rw [shapeCount_eq m hm, count_eq]
  refine le_trans ?_ (monotone 0 11 (min 11 (m-1)) m (-1) 0 (min_le_left ..))
  rw [← lengthBranches]
  refine (card_le_card ?_).trans (List.toFinset_card_le _)
  intro g hg
  exact List.mem_toFinset.mpr (includeRoutes (List.mem_toFinset.mp hg) (fun _ _ => Nat.zero_le _))

#print axioms count_eq
#print axioms shapeBound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Wide
