import Uniform2752InteriorBandCoordinates
import Uniform2752InteriorBandPositiveBlock

/-! All actual continuation reads and the children of any
admissible change have nonnegative values on both channels. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets Boundary
set_option autoImplicit false
noncomputable section

theorem Inputs.state_nonneg (p : Inputs) (b : ℕ) : Positive.state (p.stateAt b) :=
  Positive.blocks p.den p.front _ p.T0 p.T4

theorem Inputs.vector_nonneg (p : Inputs) (b d f : ℕ) : Positive.vec (p.vector b d f) := by
  have ok := p.state_nonneg b
  apply Positive.lookup _ f Positive.empty
  split
  · exact ok.1
  by_cases empty : carried (p.stateAt b).2 d = []
  · rw [empty]
    simp [Positive.flags]
  exact ok.2 _ (carried_mem empty)

theorem continuation_nn {X : Type} (p : Inputs) (a : ℕ → X → Address) (m : Bool) (b : ℕ) (x : X) :
    0 ≤ continuation p a m b x := by
  unfold continuation Inputs.responseAt
  apply mul_nonneg (by unfold scale; positivity)
  have val := p.vector_nonneg b (a b x).change (a b x).flag (index b (a b x).count)
  cases m
  · exact val.1
  exact val.2

theorem ChangeSource.nonneg {V : QFlags} {Z : QChanges} {fi : FlagIn}
    {d : ℕ} {op : Op} {W : QFlags} (src : ChangeSource V Z fi d op W)
    (ok : Positive.state (V,Z)) : Positive.flags W := by
  cases src with
  | plain => exact ok.1
  | old h => exact ok.2 _ h
  | localOp _ => exact ok.1

theorem children_nonneg {W : QFlags} (h : Positive.flags W) (f n : ℕ) (b : Bool) :
    Positive.pair (readSide (children W f).1 (children W f).2 n b) := by
  cases b
  · exact (Positive.kids h f).1 n
  exact (Positive.kids h f).2 n

#print axioms continuation_nn
#print axioms children_nonneg
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
