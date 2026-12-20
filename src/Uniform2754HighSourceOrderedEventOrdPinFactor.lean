import Uniform2754HighSourceOrderedEventOrdPinReach

/-! Two pins at one date factor exactly if one is a root child.
This applies only to one fixed label environment throughout the product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
open Finset ForestMass ForestJoint
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {R : ℕ → Finset Site} {b : ℕ → ℚ} {P : Finset Pin} {E : Field}
  {m t s : ℕ} {x c u z : Site}

theorem arc_factors (hne : u ≠ z) (hz : z ∈ kids (R s)) :
    Factors (s+1,u) (s+1,z) (arc R b P E m t x c) := by
  refine ⟨arc_unit,?_⟩
  by_cases he : (t+1,c) = (s+1,z)
  · simp only [Prod.mk.injEq,Nat.add_right_cancel_iff] at he
    obtain ⟨rfl,rfl⟩ := he
    have ha : Avoids (t+1,u) (arc R b P E m t x c) := by
      apply avoids_arc
      · intro a y v h hlt
        have := congrArg Prod.fst h
        simp only at this
        omega
      · intro h
        exact (hne (congrArg Prod.snd h).symm).elim
    rw [ha _ (mem_insert_self _ _),ha _ (mem_singleton_self _),zero_mul]
  · have ha : Avoids (s+1,z) (arc R b P E m t x c) :=
      avoids_root hz (fun e => (he e).elim)
    rw [ha _ (mem_insert_of_mem (mem_singleton_self _)),ha _ (mem_singleton_self _),mul_zero]

theorem factors_prod {ι : Type} [DecidableEq ι] (S : Finset ι) (f : ι → PinFlow Pin) {p q : Pin}
    (hp : p ≠ q) (h : ∀ i, Factors p q (f i)) : Factors p q (∏ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [prod_empty]; exact Factors.one p q
  | @insert a S ha ih =>
    rw [prod_insert ha]
    exact (h a).mul ih hp

theorem forest_factors (hne : u ≠ z) (hz : z ∈ kids (R s)) (N n t : ℕ) :
    Factors (s+1,u) (s+1,z) (forestProduct R P E (labels R b P E N) n t) := by
  have hp : (s+1,u) ≠ (s+1,z) := fun e => hne (congrArg Prod.snd e)
  apply factors_prod _ _ hp
  intro i
  apply factors_prod _ _ hp
  intro y
  change Factors _ _ (arc R b P E (N-(t+i+1)) (t+i) y (step y false) *
    arc R b P E (N-(t+i+1)) (t+i) y (step y true))
  exact (arc_factors hne hz).mul (arc_factors hne hz) hp

theorem joint_pair (hne : u ≠ z) (hz : z ∈ kids (R s))
    (hR : ∀ a, R a = ∅ ∨ ∃ y, R a = {y}) (N : ℕ) :
    let pins : Finset Pin := {(s+1,u),(s+1,z)}
    let f := forestProduct R pins E (labels R b pins E N) N 0
    ForestJoint.joint R b pins E N = f.coeff {(s+1,u)} * f.coeff {(s+1,z)} := by
  dsimp only
  rw [joint_coeff R _ E b hR N]
  exact (forest_factors hne hz N N 0).2

#print axioms joint_pair
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow
