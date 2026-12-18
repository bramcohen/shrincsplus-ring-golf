import Alias29ContactsPairVirtual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Paths Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 10800
variable {H : Type} [Fintype H] [DecidableEq H] {g : H → Status}
  {w : Window} (p : Palette 11 g w)

theorem moreMass (l : H → Option Bool) (d : Bool) :
    mixedCost g l d ≤ mixedCost (surrogate p) l d := by
  let a := signPath d
  have t (j : H) : Bounds (a.site 44) (filled a g j)
      (surrogate p j).live.toNat (surrogate p j).guardRate := by
    obtain ⟨x,y,z,k,_⟩ := validFilled a g j
    refine ⟨x,y,?_,fun s e => (k s e).trans (guardHigher p j),validGuard _⟩
    rw [sameLive];exact z
  have v := replace a (surrogate p) (filled a g) t l
  change mixedCost g l (a.dir 43) ≤ mixedCost (surrogate p) l (a.dir 43)
  rw [← mixedExact a g,← mixedExact a (surrogate p),momentEq]
  exact v

theorem moreRoles (l : H → Option Bool) (d : Bool) :
    roleFee g l d ≤ roleFee (surrogate p) l d := by
  have nz (j : H) : 0 ≤ endRate (g j) (l j) := by
    cases l j
    · exact zero_le_one
    exact Status.pairPos _
  have le (j : H) : endRate (g j) (l j) ≤ endRate (surrogate p j) (l j) := by
    cases l j
    · exact le_rfl
    exact pairHigher p j
  exact mul_le_mul (prod_le_prod (fun j _ => nz j) (fun j _ => le j))
    (moreMass p l d) (mixedPositive ..) (prod_nonneg (fun j _ => (nz j).trans (le j)))

theorem moreFinal (d i j : Bool) : finalFee d i j g ≤ finalFee d i j (surrogate p) := by
  unfold finalFee
  split_ifs
  · exact sum_le_sum fun _ _ => moreRoles p _ d
  · exact moreRoles p _ d
  exact le_rfl

def totalView {R : Type} [CommMonoid R] (w : Window) (q : ℕ) (F : Status → R) :=
  blockProduct w q (F .centered) (F (fictive 1 1))
    (fun t => F (fictive 2 t)) (fun t => F (fictive 3 t)) (F (reserveStatus w))

theorem viewProduct {R : Type} [CommMonoid R] (F : Status → R) :
    (∏ j, F (surrogate p j)) = totalView w (Fintype.card H) F := by
  unfold totalView
  apply p.factor
  intro j
  unfold surrogate Palette.assign
  split_ifs <;> rfl

def totalSum (w : Window) (q : ℕ) (F : Status → ℚ) :=
  (totalView w q (fun s => Multiplicative.ofAdd (F s))).toAdd

theorem viewSum (F : Status → ℚ) :
    (∑ j,F (surrogate p j)) = totalSum w (Fintype.card H) F := by
  rw [totalSum,←viewProduct p]
  simp

#print axioms moreFinal
#print axioms viewSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
