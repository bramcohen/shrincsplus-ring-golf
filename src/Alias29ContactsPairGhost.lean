import Alias29ContactsPairExtra
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9800
variable {H : Type} [Fintype H] [DecidableEq H]
 (w : Path) (g : H → Status) (l : H → Option Bool)

def ghostRole (j : H) := if (l j).isSome then none else some true
def ghostFee (d : Bool) :=
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
    (∏ j, discount d t m (g j) (l j) * discount d t m (g j) (ghostRole l j))

theorem addGhosts (d : Bool) : mixedCost g l d ≤ ghostFee g l d := by
  let a := signPath d
  apply sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (by norm_num [PhysicalRanks.uniform])
  have h := addHelpers (draws (source a g l)) (draws (source a g (ghostRole l))) decode
    (realize (a.site 44) t) (sourceNonneg a g l) (sourceNonneg a g (ghostRole l)) (sourceNorm a g (ghostRole l))
  rw [Masks.mean,augmentedEq] at h
  simp_rw [sourceMean] at h
  exact h

def withInner (d : Bool) :=
  ∑ t : Column, PhysicalRanks.uniform t * ∑ m : Masks.Mask, Masks.sign m *
    ((∏ j, PhysicalRanks.price (oneKey t m) (g j).live.toNat (g j).guardRate) * fixedAvoid d false t m)

theorem extraPair (e : Bool ↪ H) (d : Bool) :
    ghostFee g (lastRole e) d = withInner g d := by
  apply sum_congr rfl
  intro t _
  apply congrArg _
  apply sum_congr rfl
  intro m _
  apply congrArg _
  have z (j : H) : discount d t m (g j) (lastRole e j) *
      discount d t m (g j) (ghostRole (lastRole e) j) =
      PhysicalRanks.price (oneKey t m) (g j).live.toNat (g j).guardRate *
        (if j=e false then fixedAvoid d false t m else 1) := by
    unfold ghostRole lastRole
    by_cases a : j=e false <;> by_cases b : j=e true <;> simp [a,b,discount,outerSafe,mul_comm]
  simp_rw [z]
  rw [prod_mul_distrib]
  simp

theorem terminalIncrease (e : Bool ↪ H) (d : Bool) :
    mixedCost g (lastRole e) d ≤ withInner g d :=
  (addGhosts g _ d).trans_eq (extraPair g _ d)

#print axioms terminalIncrease
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
