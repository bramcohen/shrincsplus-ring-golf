import Uniform2752CoupledUpper

/-! Entry 71 (census 9.2.2.5): comparing upper answers at one query across the grid.
See docs/reduction/VisibleAnswer2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open scoped Classical
noncomputable section
set_option autoImplicit false

def UData.showsWord {sz : Sizes} (U : UData sz) (es : History sz) (q : Query) : Prop :=
  (U.chain q ∧ U.uavail es q = true ∧ U.phys q) ∨
  (¬ U.chain q ∧ U.fixedP q)

private theorem answer_form {sz : Sizes} (U : UData sz) (es : History sz) (q : Query) :
    U.ans es q = if U.showsWord es q then some (U.W q) else none := by
  unfold UData.ans UData.showsWord
  by_cases hc : U.chain q
  · by_cases ha : U.uavail es q = true
    · by_cases hp : U.phys q
      · simp [hc, ha, hp]
      · simp [hc, ha, hp]
    · simp [hc, ha]
  · by_cases hf : U.fixedP q
    · simp [hc, hf]
    · simp [hc, hf]

theorem Ready2752.AnswerEq.checked
    {sz : Sizes} (U V : UData sz) (es : History sz) (q : Query) :
    U.ans es q = V.ans es q ↔
      (U.showsWord es q ↔ V.showsWord es q) ∧
      (U.showsWord es q → U.W q = V.W q) := by
  rw [answer_form U es q, answer_form V es q]
  by_cases hu : U.showsWord es q <;> by_cases hv : V.showsWord es q <;> simp [hu, hv]

#print axioms Ready2752.AnswerEq.checked
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
