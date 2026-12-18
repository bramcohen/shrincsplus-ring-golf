import Alias29ColumnFamilyBlock
namespace Alias29.Shortage.Keys.Family
open ShrincsGolf ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open Short2755.Primary.RootGame.Alias29.External.Experiment Alias29.SearchCost
open Alias29.Images
noncomputable section
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 10000

variable {l pos pos' i i' : ℕ} (hl : l ≤ 3) (hp : pos < 2^40) (hr : pos' < 2^40)
    (hi : i < 7) (nt : i ≠ 3) (he : layer i = l)
    (hi' : i' < 7) (nt' : i' ≠ 3) (he' : layer i' = l)
    (v w : Leaves)
include hi nt he in
theorem good :
    Function.Injective (below v (tr i) (depth i) 0) ∧
    ∀ j, (below v (tr i) (depth i) 0 j).ok (decide (l = 0)) := by
  subst l
  obtain ⟨h,b,_⟩ := valid hi nt
  have z := below_ok _ v _ _ _ (by omega : depth i ≤ 11) b
  exact ⟨z.1,fun j => (z.2 j).1.1⟩

include hl hp hi nt he in
theorem inj : Function.Injective (addr l pos i v) := by
  obtain ⟨b,o⟩ := good hi nt he v
  refine split_inj ?_ ?_ ?_
  · intro j k e
    exact b (separate hp hp (o j) (o k)
      (Location.inj (inside hl hp (o j)) (inside hl hp (o k)) e)).2
  · intro j k e
    have u := parent_inj (Offer.inj (root_valid hl hp _ _) (root_valid hl hp _ _) e)
    exact nodes_inj _ (valid hi nt).2.2 (Prod.ext u.2.1 u.2.2)
  · exact fun j k => cross hl hp hp (o j) _ _

include hl hp hi nt he in
theorem mem (j : Block i) : region l (addr l pos i v j) := by
  cases j with
  | inl j => exact internal_region hl hp ((good hi nt he v).2 j)
  | inr j => exact ⟨rfl, Or.inr (Offer.low (root_valid hl hp _ _))⟩

include hl hp hr hi nt he hi' nt' he' in
theorem eq_pos (j : Block i) (k : Block i') (e : addr l pos i v j = addr l pos' i' w k) :
    pos = pos' := by
  have u := (good hi nt he v).2
  have t := (good hi' nt' he' w).2
  rcases j with j|j <;> rcases k with k|k
  · exact (separate hp hr (u j) (t k) (Location.inj (inside hl hp (u j)) (inside hl hr (t k)) e)).1
  · exact (cross hl hp hr (u j) _ _ e).elim
  · exact (cross hl hr hp (t k) _ _ e.symm).elim
  · exact (parent_inj (Offer.inj (root_valid hl hp _ _) (root_valid hl hr _ _) e)).1
#print axioms eq_pos
end
end Alias29.Shortage.Keys.Family
