import Uniform2752ReaderSelection
import Uniform2752ReaderPreparation

/-! Add the direct physical draws on ineligible leaves to the live
selector marginal. This gives the common physical law before any exchange
as in ReaderPreparation2752 §5. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] tab frame msg
open _root_.Uniform2752.Reader.Prep

variable {K Z : Type} [Fintype Z] [DecidableEq K] {q : ℕ}
    (T : Tags K Z) (eligible : K → Prop)
    (base : T.B → Z) (selector : T.B → FibTab) (dec : Z → BitVec 256 → Option Answer)

theorem all_rows
    (mass : SelectorMass base selector (fun b => ENNReal.ofReal (T.w b : ℝ))
      (fun z => ENNReal.ofReal ((if eligible (T.key z) then T.p z else 0 : ℚ) : ℝ)) dec)
    (starts : Z → ProbComp Starts)
    (G : Z → Starts → Rows → DigTab → Tape q → ℝ≥0∞) :
    let physical := fun z => ENNReal.ofReal (T.p z : ℝ) * expectedValue (starts z) (fun r =>
      expectedValue (Counter92.uniform Rows) (fun rows =>
        avg (fair q) (G z r rows (rawH (dec z) rows))))
    (∑ b, ENNReal.ofReal (T.w b : ℝ) * expectedValue (starts (base b)) (fun r =>
      expectedValue (ST (dec (base b))) (fun H =>
        avg (fair q) (G (base b) r (combined (selector b) H) H)))) +
    (∑ z ∈ univ.filter (fun z => ¬eligible (T.key z)), physical z) =
    ∑ z, physical z := by
  intro physical
  rw [selected_rows base selector _ _ dec mass starts G, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : eligible (T.key z)
  · simp only [physical, if_pos h, if_neg (not_not.mpr h), add_zero]
  · simp only [if_neg h, Rat.cast_zero, ENNReal.ofReal_zero, zero_mul, if_pos h, zero_add]

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
