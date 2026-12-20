import Uniform2754LatePrefixPools
import Uniform2754LatePrefixDirectSum

/-! Sum over the enumerated physical choices for fixed thinning and service. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {n : ℕ} {r : Row} {t : ℕ} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}
variable (h : Inventory r t s B d) (m mode : ℕ) (F : Move → ℚ) (nn : ∀ v, 0 ≤ F v)

private theorem two_bound {A : Type} (l : Bool → List A) (cost : A → ℚ) (f : Bool → ℚ)
    (le : ∀ a, ((l a).map cost).sum ≤ f a) :
    (([false,true].flatMap l).map cost).sum ≤ sumTwo f := by
  rw [sum_bind]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,sumTwo]
  exact add_le_add (le false) (le true)

include h nn

theorem additions_bound (a : Bool) :
    ((additions r t s m (pools r t B d) a).map (Plan.cost r t s m mode d F)).sum ≤
      activation r t s m (m+(mode == 2).toNat) a F := by
  unfold additions activation
  dsimp only
  split
  · simp
  rw [List.map_append,List.sum_append]
  apply add_le_add
  · split
    · exact direct_pool _ _ _ _ _ _ _ _ _ nn _ _ (pool_total h a _ _) (pool_total h a _ _)
    · simp
  split
  · apply two_bound
    intro c
    split
    · exact pairs_bound h m mode a c F nn
    · simp
  · simp

theorem plans_bound :
    ((plans r t s m mode (pools r t B d)).map (Plan.cost r t s m mode d F)).sum ≤
      budget r t s m mode F := by
  have idle :
      ((if idleOK r t s mode then [Plan.idle] else []).map (Plan.cost r t s m mode d F)).sum =
        if idleOK r t s mode then F (idleMove s (m+(mode == 2).toNat) (idleCheck r t s m mode)) else 0 := by
    split <;> simp [Plan.cost,Plan.mass,Plan.move]
  unfold plans budget
  dsimp only
  split
  · exact le_of_eq idle
  rw [List.map_append,List.sum_append]
  exact add_le_add (le_of_eq idle) (two_bound _ _ _ (additions_bound h m mode F nn))

#print axioms plans_bound
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
