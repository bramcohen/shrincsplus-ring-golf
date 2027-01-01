import Uniform2752CoupledUpper

/-! Entry 70 (census 9.2.2.5.1): direct reduction of UData.ans.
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

theorem Ready2752.AnswerForm.checked
    {sz : Sizes} (U : UData sz) (es : History sz) (q : Query) :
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

#print axioms Ready2752.AnswerForm.checked
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
