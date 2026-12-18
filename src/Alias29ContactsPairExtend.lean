import Alias29ContactsPairScalar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1150000
set_option maxRecDepth 8800
variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I]
  (μ ν : H → I → ℚ) (f : H → I → End)

def both (a c : H → End) : H ⊕ H → End := Sum.elim a c
def augmented (b : End) :=
  Masks.average μ f (fun a => Masks.average ν f (fun c => Masks.ind (Guard (both a c) b)))

theorem addHelpers (b : End) (hp : ∀ j x, 0 ≤ μ j x) (hq : ∀ j x, 0 ≤ ν j x)
    (s : ∀ j, ∑ x,ν j x=1) :
    Masks.average μ f (fun a => Masks.ind (Guard a b)) ≤ augmented μ ν f b := by
  have t : (∑ y : H → I, ∏ j, ν j (y j))=1 := by
    rw [←Fintype.prod_sum ν];simp [s]
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hp _ _)
  unfold Masks.average
  refine le_trans (le_of_eq (one_mul _).symm) ?_
  rw [←t,sum_mul]
  apply sum_le_sum
  intro z _
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hq _ _)
  simp only [Masks.ind]
  split
  · rename_i g
    simp only [Masks.splitGuard] at g ⊢
    apply le_of_eq
    symm;apply if_pos
    intro i;obtain ⟨j,h⟩ := g i;exact ⟨.inl j,h⟩
  split <;> norm_num

def silence (b : End) (m : Masks.Mask) (a : H → End) := ∏ j, Masks.silent (a j) b m
theorem expandBoth (b : End) (a c : H → End) :
    Masks.ind (Guard (both a c) b) =
      ∑ m : Masks.Mask, Masks.sign m * silence b m a * silence b m c := by
  rw [Masks.signedExpansion]
  apply sum_congr rfl
  intro m _
  rw [Fintype.prod_sum_type,←mul_assoc]
  rfl

theorem augmentedEq (b : End) :
    augmented μ ν f b =
      ∑ m : Masks.Mask, Masks.sign m *
        ∏ j, (∑ x, μ j x * Masks.silent (f j x) b m) *
             (∑ x, ν j x * Masks.silent (f j x) b m) := by
  unfold augmented
  simp_rw [expandBoth,Masks.avgSum]
  apply sum_congr rfl
  intro m _
  simp_rw [Masks.avgScale ν f]
  rw [prod_mul_distrib]
  let y := Masks.average ν f (silence b m)
  change Masks.average μ f (fun a => Masks.sign m * silence b m a * y) = _
  simp_rw [mul_right_comm (Masks.sign m) _ y]
  rw [Masks.avgScale]
  unfold y; rw [show silence b m = fun a : H → End => ∏ j, Masks.silent (a j) b m from rfl, Masks.avgProduct ν f (fun z => Masks.silent z b m), Masks.avgProduct μ f (fun z => Masks.silent z b m)]
  ring

#print axioms augmentedEq
#print axioms addHelpers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
