import Alias29Geometry
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Ring

/-! A direct observation fixes one direction bit at its parent. The
signed displacement of its child has magnitude one on a visit, zero on
a centered send, and two on an alternate send. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

namespace Prefix

def serviceBit (c visit far : Bool) := if visit = far then c else !c

def directLift (c visit far : Bool) : ℤ :=
  if visit then 1 - 2*(c.toNat : ℤ) else if far then 2 - 4*(c.toNat : ℤ) else 0

theorem direct_size (c visit far : Bool) :
    (directLift c visit far).natAbs = (if visit then 1 else if far then 2 else 0) := by
  revert c visit far
  decide +kernel

theorem direct_parent (x y : ℤ) (c d visit : Bool)
    (obs : Geometry.child y (if visit then d else !d).toNat = Geometry.child x (!c).toNat) :
    d = serviceBit c visit (decide (¬Geometry.same y x)) ∧
    Geometry.same (Geometry.child x c.toNat + directLift c visit
      (decide (¬Geometry.same y x))) (Geometry.child y d.toNat) := by
  by_cases e : Geometry.same y x <;> cases visit <;> cases c <;> cases d <;>
    simp [e,serviceBit,directLift,Geometry.child] at obs ⊢ <;>
    unfold Geometry.same at * <;> omega

theorem direct_average (near far : ℚ) (discount : Bool) (visit leave join : ℚ) :
    near / 2 * visit + far / 2 * visit +
      far / 2 * (if discount then 1 else 2) * leave + near / 2 * join =
      (near + far) / 2 * visit + (if discount then far / 2 else far) * leave + near / 2 * join := by
  cases discount <;> simp <;> ring

#print axioms direct_parent
#print axioms direct_average
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
